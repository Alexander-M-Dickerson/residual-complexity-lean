"""Regenerate the self-contained reader and subject guide. Python 3.10 or later."""
from html import escape as esc
from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
topics=[
(2,'Lemma 1','Signal overlap','5, 20–21','population_redundancy','For standardized signals, the sum of the individual R² values is at most the largest signal covariance eigenvalue times the joint R². The proof includes the intercept and allows collinear signals.'),
(3,'Proposition 1','Risk premia','5–7, 21','infinite_premia','A finite Sharpe cap controls all portfolios, including those with zero variance. Uniform caps control one infinite sequence of premia. A separate theorem constructs portfolios when no cap exists.'),
(4,'Proposition 2','Optimal fixed predictors','8–10, 21','varianceShare_maximum','Choose the predictors before drawing the coefficients. The maximum fraction of expected predictive variance explained equals the sum of the leading eigenvalues divided by the trace. We average the variances before dividing.'),
(5,'Corollary 1 · IA.1','Principal components','10–11, 27–28','isotropic_limit','With positive isotropic scale, principal components attain the maximum. If average signal variance is bounded away from zero and the largest eigenvalue is bounded, predictors of sublinear rank explain a vanishing fraction of expected predictive variance. The result for unequal prior variances uses a bound on total predictability.'),
(6,'Proposition 3','The simple strategy','13–14, 21','test_affine_score','The test expectation holds the true and fitted coefficients fixed. Consistency of OLS uses a joint limit for the sample Gram matrix and response moments. That law of large numbers is an input.'),
(7,'Proposition 3','Residual ridge','14, 21','ridge_return_of_trace','The ridge cross term and centered quadratic term vanish in probability under the stated moments. The normalized mixed trace limit is assumed. Strict inequalities use additional nondegeneracy.'),
(8,'Remark IA.2','Omitted signals','28–29','inverse_weighted_trace','A uniform positive lower bound on the observed eigenvalues suffices to control the inverse-weighted trace. In the paired example, small cross covariances still account for a positive fraction of expected predictive variance.'),
(9,'Remark IA.3 · Examples','Spectral limits and optimal timing','12, 29–32','finite_rank_capture','The spectral limits hold at each fixed rank. Growing ranks require separate bounds. Optimal timing is a separate calculation over square-integrable exposures. The kernel limit, market spanning and numerical calibrations remain outside Lean.')]
def load(p):return (R/p).read_text(encoding='utf8')
def render():
 rows=json.loads(load('declarations.json'))
 if len(rows)!=len({r['name'] for r in rows}):raise ValueError('Duplicate declaration')
 html=load('reader.template.html')
 nav=[];cards=[];md=['# Theorem map\n','[Residual Complexity](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7771622) · Public version on SSRN · 30 November 2026\n','Each heading links to the offline reader. Download the [PDF](report/verification.pdf) and [HTML](START_HERE.html) to use their internal links. Source line numbers below refer to the Lean modules. The [index](declarations.json) includes the printed types. Names below omit the common namespace '+chr(96)+'ResidualComplexity'+chr(96)+'.\n']
 for page,title,short,loc,main,desc in topics:
  group=[x for x in rows if x['page']==page]
  group.sort(key=lambda x:(not x['name'].endswith('.'+main),x['module'],x['line']))
  assert group[0]['name'].endswith('.'+main)
  nav.append(f'<a href="#s{page}"><small>{title}</small>{short}</a>')
  cards.append(f'<section id="s{page}"><header><div class="eyebrow">{title} &nbsp; / &nbsp; Paper pp. {loc}</div><h2>{short}</h2><p>{desc}</p><a class="pdf" href="report/verification.pdf#page={page}">Supplement p. {page} ↗</a></header>')
  md+=['## ['+title+' · '+short+'](START_HERE.html#s'+str(page)+')\n',desc+'\n',f'Paper PDF pp. {loc}. Supplement p. {page}.\n','| Name | Kind | Source |','|---|---|---|']
  for x in group:
   n=x['name'].split('.',1)[1];m=x['module'];p='lean/'+x['file'];l=x['line'];end=x['last']
   code='\n'.join(load(p).splitlines()[l-1:end])
   if hashlib.sha256(code.encode()).hexdigest()!=x['code_sha256']:raise ValueError(n)
   kind='definition' if x['kind']=='def' else 'theorem'
   ax=', '.join(x['axioms']) or 'none'
   cards.append(f'''<details class="result" id="{n}" data-kind="{kind}"><summary><span><small>{kind} · {m}</small><b>{n}</b></span></summary>
<div class="inside"><a href="#{n}">Permalink</a> · <a href="{p}">{m}.lean · lines {l}–{end}</a>
<h3>Printed statement</h3><pre class="statement" tabindex="0">{esc(x["printed"])}</pre>
<h3>Lean source</h3><pre class="proof" tabindex="0">{esc(code)}</pre>
<p class="meta">Transitive axioms &nbsp; {esc(ax)}</p></div></details>''')
   md.append(f'| [{n}](START_HERE.html#{n}) | {kind} | [{m} · {l}–{end}]({p}#L{l}-L{end}) |')
  cards.append('</section>');md.append('')
 assert sum(c.startswith('<details') for c in cards)==len(rows)
 return {'START_HERE.html':html.replace('<!--MENU-->',''.join(nav)).replace('<!--CONTENT-->','\n'.join(cards)),'THEOREMS.md':'\n'.join(md)+'\n'}
if __name__=='__main__':
 for p,t in render().items():(R/p).write_text(t,encoding='utf8',newline='\n')
