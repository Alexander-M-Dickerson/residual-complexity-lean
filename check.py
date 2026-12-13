"""Check the extracted evidence and source files without starting Lean."""
from pathlib import Path
import json,re,hashlib,csv,sys
R=Path(__file__).resolve().parent
def require(test,label):
 if not test:raise ValueError(label)
def sha(p):return hashlib.sha256((R/p).read_bytes()).hexdigest()
def text(p):return (R/p).read_text(encoding='utf8')
def data(p):return json.loads(text(p))
def validate():
 files={}
 for s in text('MANIFEST.sha256').splitlines():
  require(re.fullmatch(r'[a-f0-9]{64}  [a-zA-Z0-9_./-]+',s),'Malformed manifest')
  h,p=s.split('  ')
  require(p not in files and not p.startswith('/') and '..' not in p and (R/p).resolve().is_relative_to(R),p)
  require(sha(p)==h,'File mismatch '+p)
  files[p]=h
 require({'verify.sh','verify.cmd','lean/Recheck.lean','lean/Verify.lean','declarations.json','evidence/kernel.log','START_HERE.html','reader.py','reader.template.html'}<=files.keys(),'Incomplete manifest')
 require(('= '+str(len(files))+' ]') in text('verify.sh'),'Unexpected manifest length')
 rec=data('evidence/verification.json')
 rows=data('declarations.json');names=[r['name'] for r in rows];aux=rec['auxiliary']
 require(len(names)==162 and len(set(names+aux))==180,'Inventory')
 require(sum(d['kind']=='theorem' for d in rows)==141,'Theorem count')
 require(rec['toolchain']==text('lean/lean-toolchain').strip()=='leanprover/lean4:v4.36.0','Lean version')
 lock={x['name']:x['rev'] for x in data('lean/lake-manifest.json')['packages']}
 require(len(lock)==9 and lock==rec['pins'],'Lock mismatch')
 for k,v in rec['hashes'].items():require(files.get(k)==v,k)
 for k,v in rec['diagnostics'].items():
  require(v['complete'] and v['errors']==v['warnings']==0 and v['sha256']==files.get('lean/'+k),k)
 require(set(rec['diagnostics'])=={p[5:] for p in files if p.startswith('lean/') and p.endswith('.lean') and p!='lean/Recheck.lean'},'Missing diagnostics')
 require(len(rec['tests'])==6 and sum(rec['tests'].values())==65,'Test coverage')
 for k,v in rec['tests'].items():require(len(re.findall(r'^example\b',text('lean/Tests/'+k),re.M))==v,k)
 directives=text('lean/Verify.lean')
 for cmd in ['#check','#print axioms']:require(re.findall('^'+cmd+r' (\S+)$',directives,re.M)==names+aux,cmd)
 raw=text('evidence/kernel.log')
 lines=raw.splitlines()
 header=[s.split('|') for s in lines[:len(names+aux)]]
 require(all(len(a)==3 for a in header) and sorted(n for n,k,h in header)==sorted(names+aux),'Lean inventory')
 hashes={n:h for n,k,h in header}
 body='\n'.join(lines[len(header):]).strip()
 require(set(rec['lean_verify'])==set(names+aux),'Axiom inventory')
 for i,n in enumerate(names+aux):
  require(body.startswith(n),n)
  stmt,body=body.split("'"+n+"' ",1)
  m=re.match(r'(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*',body)
  require(m,'Missing axioms '+n)
  ax=sorted(a.strip() for a in (m[1] or '').split(',') if a.strip())
  require(ax==rec['lean_verify'][n] and set(ax)<={'Classical.choice','propext','Quot.sound'},n)
  if i<len(rows):
   r=rows[i]
   require(r['type_hash']==hashes[n] and r['axioms']==ax and r['printed']==stmt.rstrip(),'Type or axiom record '+n)
   require(files['lean/'+r['file']]==r['source_sha256'],n)
  body=body[m.end():]
 require(not body.strip(),'Unexpected kernel output')
 with (R/'declarations.csv').open(encoding='utf8',newline='') as f:
  mini=list(csv.DictReader(f))
 require(len(mini)==len(rows) and all(all(str(a[k])==v for k,v in b.items()) for a,b in zip(rows,mini)),'CSV index')
 from reader import render
 for file,value in render().items():require(text(file)==value,'Reader mismatch '+file)
 print('INTEGRITY ONLY. Files and saved records agree. Lean has not run.')
if __name__=='__main__':
 try:validate()
 except Exception as e:
  print('INCOMPLETE',e,file=sys.stderr)
  sys.exit(4)
