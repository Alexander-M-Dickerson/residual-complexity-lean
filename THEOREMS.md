# Theorem map

[Residual Complexity](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7771622) · Public version on SSRN · 30 November 2026

Each heading links to the offline reader. Download the [PDF](report/verification.pdf) and [HTML](START_HERE.html) to use their internal links. Source line numbers below refer to the Lean modules. The [index](declarations.json) includes the printed types. Names below omit the common namespace `ResidualComplexity`.

## [Lemma 1 · Signal overlap](START_HERE.html#s2)

For standardized signals, the sum of the individual R² values is at most the largest signal covariance eigenvalue times the joint R². The proof includes the intercept and allows collinear signals.

Paper PDF pp. 5, 20–21. Supplement p. 2.

| Name | Kind | Source |
|---|---|---|
| [population_redundancy](START_HERE.html#population_redundancy) | theorem | [Centered · 91–113](lean/ResidualComplexity/Centered.lean#L91-L113) |
| [intercept](START_HERE.html#intercept) | definition | [Centered · 18–19](lean/ResidualComplexity/Centered.lean#L18-L19) |
| [centeredL2](START_HERE.html#centeredL2) | definition | [Centered · 22–23](lean/ResidualComplexity/Centered.lean#L22-L23) |
| [centeredL2_ae](START_HERE.html#centeredL2_ae) | theorem | [Centered · 25–32](lean/ResidualComplexity/Centered.lean#L25-L32) |
| [centered_inner](START_HERE.html#centered_inner) | theorem | [Centered · 34–39](lean/ResidualComplexity/Centered.lean#L34-L39) |
| [centered_norm_sq](START_HERE.html#centered_norm_sq) | theorem | [Centered · 41–43](lean/ResidualComplexity/Centered.lean#L41-L43) |
| [intercept_inner](START_HERE.html#intercept_inner) | theorem | [Centered · 45–50](lean/ResidualComplexity/Centered.lean#L45-L50) |
| [regressionFit](START_HERE.html#regressionFit) | definition | [Centered · 53–58](lean/ResidualComplexity/Centered.lean#L53-L58) |
| [centered_gram](START_HERE.html#centered_gram) | theorem | [Centered · 61–63](lean/ResidualComplexity/Centered.lean#L61-L63) |
| [centered_regression](START_HERE.html#centered_regression) | theorem | [Centered · 67–87](lean/ResidualComplexity/Centered.lean#L67-L87) |
| [standardized_share](START_HERE.html#standardized_share) | theorem | [Centered · 117–123](lean/ResidualComplexity/Centered.lean#L117-L123) |
| [signal_count](START_HERE.html#signal_count) | theorem | [Centered · 127–148](lean/ResidualComplexity/Centered.lean#L127-L148) |
| [centered_orthogonal_intercept](START_HERE.html#centered_orthogonal_intercept) | theorem | [Centered · 189–193](lean/ResidualComplexity/Centered.lean#L189-L193) |
| [orthogonal_shares](START_HERE.html#orthogonal_shares) | theorem | [Centered · 197–236](lean/ResidualComplexity/Centered.lean#L197-L236) |
| [inner_sq_le](START_HERE.html#inner_sq_le) | theorem | [FiniteBounds · 14–18](lean/ResidualComplexity/FiniteBounds.lean#L14-L18) |
| [covariance_redundancy](START_HERE.html#covariance_redundancy) | theorem | [FiniteBounds · 24–53](lean/ResidualComplexity/FiniteBounds.lean#L24-L53) |
| [matrix_rayleigh_bound](START_HERE.html#matrix_rayleigh_bound) | theorem | [Spectral · 102–115](lean/ResidualComplexity/Spectral.lean#L102-L115) |
| [largestEigenvalue](START_HERE.html#largestEigenvalue) | definition | [Spectral · 118–120](lean/ResidualComplexity/Spectral.lean#L118-L120) |
| [eigenvalue_le_largest](START_HERE.html#eigenvalue_le_largest) | theorem | [Spectral · 122–125](lean/ResidualComplexity/Spectral.lean#L122-L125) |
| [largestEigenvalue_nonneg](START_HERE.html#largestEigenvalue_nonneg) | theorem | [Spectral · 127–130](lean/ResidualComplexity/Spectral.lean#L127-L130) |
| [covariance_redundancy_eigenvalue](START_HERE.html#covariance_redundancy_eigenvalue) | theorem | [Spectral · 134–147](lean/ResidualComplexity/Spectral.lean#L134-L147) |
| [redundancy_projection_ratio](START_HERE.html#redundancy_projection_ratio) | theorem | [Spectral · 151–172](lean/ResidualComplexity/Spectral.lean#L151-L172) |

## [Proposition 1 · Risk premia](START_HERE.html#s3)

A finite Sharpe cap controls all portfolios, including those with zero variance. Uniform caps control one infinite sequence of premia. A separate theorem constructs portfolios when no cap exists.

Paper PDF pp. 5–7, 21. Supplement p. 3.

| Name | Kind | Source |
|---|---|---|
| [infinite_premia](START_HERE.html#infinite_premia) | theorem | [Returns · 106–142](lean/ResidualComplexity/Returns.lean#L106-L142) |
| [BoundaryChecks.singularCov](START_HERE.html#BoundaryChecks.singularCov) | definition | [BoundaryChecks · 13–13](lean/ResidualComplexity/BoundaryChecks.lean#L13-L13) |
| [BoundaryChecks.singularCov_psd](START_HERE.html#BoundaryChecks.singularCov_psd) | theorem | [BoundaryChecks · 15–18](lean/ResidualComplexity/BoundaryChecks.lean#L15-L18) |
| [BoundaryChecks.singular_finite_sharpe](START_HERE.html#BoundaryChecks.singular_finite_sharpe) | theorem | [BoundaryChecks · 21–23](lean/ResidualComplexity/BoundaryChecks.lean#L21-L23) |
| [BoundaryChecks.singular_premium_bound](START_HERE.html#BoundaryChecks.singular_premium_bound) | theorem | [BoundaryChecks · 26–30](lean/ResidualComplexity/BoundaryChecks.lean#L26-L30) |
| [BoundaryChecks.null_direction_arbitrage](START_HERE.html#BoundaryChecks.null_direction_arbitrage) | theorem | [BoundaryChecks · 33–39](lean/ResidualComplexity/BoundaryChecks.lean#L33-L39) |
| [pricing_kernel_bound](START_HERE.html#pricing_kernel_bound) | theorem | [Centered · 152–172](lean/ResidualComplexity/Centered.lean#L152-L172) |
| [portfolio_moments](START_HERE.html#portfolio_moments) | theorem | [Centered · 176–187](lean/ResidualComplexity/Centered.lean#L176-L187) |
| [AllPortfolioSharpeBound](START_HERE.html#AllPortfolioSharpeBound) | definition | [Portfolio · 16–17](lean/ResidualComplexity/Portfolio.lean#L16-L17) |
| [premium_norm_bound](START_HERE.html#premium_norm_bound) | theorem | [Portfolio · 21–38](lean/ResidualComplexity/Portfolio.lean#L21-L38) |
| [zero_variance_zero_mean](START_HERE.html#zero_variance_zero_mean) | theorem | [Portfolio · 43–48](lean/ResidualComplexity/Portfolio.lean#L43-L48) |
| [premium_count_bound](START_HERE.html#premium_count_bound) | theorem | [Portfolio · 52–65](lean/ResidualComplexity/Portfolio.lean#L52-L65) |
| [square_summable_of_uniform_bound](START_HERE.html#square_summable_of_uniform_bound) | theorem | [Portfolio · 69–72](lean/ResidualComplexity/Portfolio.lean#L69-L72) |
| [squaredSharpeSet](START_HERE.html#squaredSharpeSet) | definition | [Returns · 18–19](lean/ResidualComplexity/Returns.lean#L18-L19) |
| [squaredSharpeSup](START_HERE.html#squaredSharpeSup) | definition | [Returns · 22–23](lean/ResidualComplexity/Returns.lean#L22-L23) |
| [sharpe_bound_iff](START_HERE.html#sharpe_bound_iff) | theorem | [Returns · 25–40](lean/ResidualComplexity/Returns.lean#L25-L40) |
| [tangency_attains](START_HERE.html#tangency_attains) | theorem | [Returns · 44–64](lean/ResidualComplexity/Returns.lean#L44-L64) |
| [tangency_of_no_null_premium](START_HERE.html#tangency_of_no_null_premium) | theorem | [Returns · 68–80](lean/ResidualComplexity/Returns.lean#L68-L80) |
| [premium_bound_of_sup](START_HERE.html#premium_bound_of_sup) | theorem | [Returns · 83–88](lean/ResidualComplexity/Returns.lean#L83-L88) |
| [sharpe_cases](START_HERE.html#sharpe_cases) | theorem | [Returns · 92–102](lean/ResidualComplexity/Returns.lean#L92-L102) |
| [premium_spike](START_HERE.html#premium_spike) | theorem | [Returns · 146–161](lean/ResidualComplexity/Returns.lean#L146-L161) |
| [unbounded_sharpe_sequence](START_HERE.html#unbounded_sharpe_sequence) | theorem | [Returns · 165–200](lean/ResidualComplexity/Returns.lean#L165-L200) |
| [ordinary_sharpe_iff](START_HERE.html#ordinary_sharpe_iff) | theorem | [Returns · 204–229](lean/ResidualComplexity/Returns.lean#L204-L229) |
| [scaled_sharpe_iff](START_HERE.html#scaled_sharpe_iff) | theorem | [Returns · 233–252](lean/ResidualComplexity/Returns.lean#L233-L252) |
| [rayleigh_attained](START_HERE.html#rayleigh_attained) | theorem | [Returns · 256–271](lean/ResidualComplexity/Returns.lean#L256-L271) |

## [Proposition 2 · Optimal fixed predictors](START_HERE.html#s4)

Choose the predictors before drawing the coefficients. The maximum fraction of expected predictive variance explained equals the sum of the leading eigenvalues divided by the trace. We average the variances before dividing.

Paper PDF pp. 8–10, 21. Supplement p. 4.

| Name | Kind | Source |
|---|---|---|
| [varianceShare_maximum](START_HERE.html#varianceShare_maximum) | theorem | [VarianceShare · 65–99](lean/ResidualComplexity/VarianceShare.lean#L65-L99) |
| [realize_predictor_space](START_HERE.html#realize_predictor_space) | theorem | [Approximation · 18–36](lean/ResidualComplexity/Approximation.lean#L18-L36) |
| [transformed_directions_injective](START_HERE.html#transformed_directions_injective) | theorem | [Approximation · 39–47](lean/ResidualComplexity/Approximation.lean#L39-L47) |
| [trace_eigenspace](START_HERE.html#trace_eigenspace) | theorem | [Approximation · 52–59](lean/ResidualComplexity/Approximation.lean#L52-L59) |
| [simpleShare_maximum_of_trace](START_HERE.html#simpleShare_maximum_of_trace) | theorem | [Approximation · 63–102](lean/ResidualComplexity/Approximation.lean#L63-L102) |
| [trace_euclidean](START_HERE.html#trace_euclidean) | theorem | [Approximation · 105–107](lean/ResidualComplexity/Approximation.lean#L105-L107) |
| [expected_transformed_inner](START_HERE.html#expected_transformed_inner) | theorem | [Approximation · 113–132](lean/ResidualComplexity/Approximation.lean#L113-L132) |
| [simpleShare](START_HERE.html#simpleShare) | definition | [Approximation · 136–140](lean/ResidualComplexity/Approximation.lean#L136-L140) |
| [simpleShare_eq_trace](START_HERE.html#simpleShare_eq_trace) | theorem | [Approximation · 143–161](lean/ResidualComplexity/Approximation.lean#L143-L161) |
| [predictive_content_posSemidef](START_HERE.html#predictive_content_posSemidef) | theorem | [Approximation · 165–194](lean/ResidualComplexity/Approximation.lean#L165-L194) |
| [simpleShare_maximum](START_HERE.html#simpleShare_maximum) | theorem | [Approximation · 198–217](lean/ResidualComplexity/Approximation.lean#L198-L217) |
| [simpleShare_eigenspace](START_HERE.html#simpleShare_eigenspace) | theorem | [Approximation · 221–239](lean/ResidualComplexity/Approximation.lean#L221-L239) |
| [predictor_gram_invertible](START_HERE.html#predictor_gram_invertible) | theorem | [ApproximationOLS · 15–22](lean/ResidualComplexity/ApproximationOLS.lean#L15-L22) |
| [ols_projection](START_HERE.html#ols_projection) | theorem | [ApproximationOLS · 26–41](lean/ResidualComplexity/ApproximationOLS.lean#L26-L41) |
| [ols_captured_variance](START_HERE.html#ols_captured_variance) | theorem | [ApproximationOLS · 45–60](lean/ResidualComplexity/ApproximationOLS.lean#L45-L60) |
| [predictive_spectrum_invariant](START_HERE.html#predictive_spectrum_invariant) | theorem | [ApproximationOLS · 65–78](lean/ResidualComplexity/ApproximationOLS.lean#L65-L78) |
| [signal_energy](START_HERE.html#signal_energy) | theorem | [ApproximationOLS · 85–97](lean/ResidualComplexity/ApproximationOLS.lean#L85-L97) |
| [populationSlope](START_HERE.html#populationSlope) | definition | [ApproximationOLS · 100–102](lean/ResidualComplexity/ApproximationOLS.lean#L100-L102) |
| [populationSlope_minimizes](START_HERE.html#populationSlope_minimizes) | theorem | [ApproximationOLS · 106–122](lean/ResidualComplexity/ApproximationOLS.lean#L106-L122) |
| [simpleShare_eq_population](START_HERE.html#simpleShare_eq_population) | theorem | [ApproximationOLS · 126–137](lean/ResidualComplexity/ApproximationOLS.lean#L126-L137) |
| [covariance_factor_exists](START_HERE.html#covariance_factor_exists) | theorem | [ApproximationOLS · 142–149](lean/ResidualComplexity/ApproximationOLS.lean#L142-L149) |
| [best_limit_iff](START_HERE.html#best_limit_iff) | theorem | [Limits · 13–16](lean/ResidualComplexity/Limits.lean#L13-L16) |
| [secondMoment](START_HERE.html#secondMoment) | definition | [Population · 20–21](lean/ResidualComplexity/Population.lean#L20-L21) |
| [expected_quadratic_form](START_HERE.html#expected_quadratic_form) | theorem | [Population · 26–38](lean/ResidualComplexity/Population.lean#L26-L38) |
| [expected_total_energy](START_HERE.html#expected_total_energy) | theorem | [Population · 41–44](lean/ResidualComplexity/Population.lean#L41-L44) |
| [projection_energy_identity](START_HERE.html#projection_energy_identity) | theorem | [Population · 49–54](lean/ResidualComplexity/Population.lean#L49-L54) |
| [expected_projected_energy](START_HERE.html#expected_projected_energy) | theorem | [Population · 58–63](lean/ResidualComplexity/Population.lean#L58-L63) |
| [secondMoment_linear_image](START_HERE.html#secondMoment_linear_image) | theorem | [Population · 68–81](lean/ResidualComplexity/Population.lean#L68-L81) |
| [frameProjection](START_HERE.html#frameProjection) | definition | [Projection · 15–16](lean/ResidualComplexity/Projection.lean#L15-L16) |
| [frameProjection_apply](START_HERE.html#frameProjection_apply) | theorem | [Projection · 19–21](lean/ResidualComplexity/Projection.lean#L19-L21) |
| [trace_frameProjection](START_HERE.html#trace_frameProjection) | theorem | [Projection · 23–36](lean/ResidualComplexity/Projection.lean#L23-L36) |
| [frameProjection_eq_starProjection](START_HERE.html#frameProjection_eq_starProjection) | theorem | [Projection · 39–44](lean/ResidualComplexity/Projection.lean#L39-L44) |
| [ky_fan_projection](START_HERE.html#ky_fan_projection) | theorem | [Projection · 48–58](lean/ResidualComplexity/Projection.lean#L48-L58) |
| [projection_share_bound](START_HERE.html#projection_share_bound) | theorem | [Projection · 62–73](lean/ResidualComplexity/Projection.lean#L62-L73) |
| [eigenframe_attains](START_HERE.html#eigenframe_attains) | theorem | [Projection · 77–88](lean/ResidualComplexity/Projection.lean#L77-L88) |
| [projection_dimension_bound](START_HERE.html#projection_dimension_bound) | theorem | [Projection · 91–107](lean/ResidualComplexity/Projection.lean#L91-L107) |
| [share_scale_invariant](START_HERE.html#share_scale_invariant) | theorem | [Projection · 112–116](lean/ResidualComplexity/Projection.lean#L112-L116) |
| [ky_fan_symmetric_operator](START_HERE.html#ky_fan_symmetric_operator) | theorem | [Projection · 120–131](lean/ResidualComplexity/Projection.lean#L120-L131) |
| [ky_fan_top_k](START_HERE.html#ky_fan_top_k) | theorem | [Projection · 136–168](lean/ResidualComplexity/Projection.lean#L136-L168) |
| [weighted_selection_bound](START_HERE.html#weighted_selection_bound) | theorem | [Spectral · 17–34](lean/ResidualComplexity/Spectral.lean#L17-L34) |
| [quadratic_form_eigenbasis](START_HERE.html#quadratic_form_eigenbasis) | theorem | [Spectral · 41–50](lean/ResidualComplexity/Spectral.lean#L41-L50) |
| [quadratic_form_le_eigen_cap](START_HERE.html#quadratic_form_le_eigen_cap) | theorem | [Spectral · 53–59](lean/ResidualComplexity/Spectral.lean#L53-L59) |
| [frame_overlap_properties](START_HERE.html#frame_overlap_properties) | theorem | [Spectral · 63–74](lean/ResidualComplexity/Spectral.lean#L63-L74) |
| [ky_fan_frame](START_HERE.html#ky_fan_frame) | theorem | [Spectral · 78–92](lean/ResidualComplexity/Spectral.lean#L78-L92) |
| [integrable_second_products](START_HERE.html#integrable_second_products) | theorem | [VarianceShare · 24–29](lean/ResidualComplexity/VarianceShare.lean#L24-L29) |
| [centered_signal_variance](START_HERE.html#centered_signal_variance) | theorem | [VarianceShare · 33–42](lean/ResidualComplexity/VarianceShare.lean#L33-L42) |
| [varianceShare](START_HERE.html#varianceShare) | definition | [VarianceShare · 46–50](lean/ResidualComplexity/VarianceShare.lean#L46-L50) |
| [varianceShare_eq_simpleShare](START_HERE.html#varianceShare_eq_simpleShare) | theorem | [VarianceShare · 53–61](lean/ResidualComplexity/VarianceShare.lean#L53-L61) |

## [Corollary 1 · IA.1 · Principal components](START_HERE.html#s5)

With positive isotropic scale, principal components attain the maximum. If average signal variance is bounded away from zero and the largest eigenvalue is bounded, predictors of sublinear rank explain a vanishing fraction of expected predictive variance. The result for unequal prior variances uses a bound on total predictability.

Paper PDF pp. 10–11, 27–28. Supplement p. 5.

| Name | Kind | Source |
|---|---|---|
| [isotropic_limit](START_HERE.html#isotropic_limit) | theorem | [Corollary · 91–106](lean/ResidualComplexity/Corollary.lean#L91-L106) |
| [modelShares](START_HERE.html#modelShares) | definition | [Corollary · 18–20](lean/ResidualComplexity/Corollary.lean#L18-L20) |
| [isotropic_maximum](START_HERE.html#isotropic_maximum) | theorem | [Corollary · 23–43](lean/ResidualComplexity/Corollary.lean#L23-L43) |
| [isotropic_bounds](START_HERE.html#isotropic_bounds) | theorem | [Corollary · 46–87](lean/ResidualComplexity/Corollary.lean#L46-L87) |
| [heterogeneous_bounds](START_HERE.html#heterogeneous_bounds) | theorem | [Heterogeneous · 18–67](lean/ResidualComplexity/Heterogeneous.lean#L18-L67) |
| [heterogeneous_necessary](START_HERE.html#heterogeneous_necessary) | theorem | [Heterogeneous · 71–81](lean/ResidualComplexity/Heterogeneous.lean#L71-L81) |
| [heterogeneous_caps](START_HERE.html#heterogeneous_caps) | theorem | [Heterogeneous · 85–99](lean/ResidualComplexity/Heterogeneous.lean#L85-L99) |
| [heterogeneous_trace_rate](START_HERE.html#heterogeneous_trace_rate) | theorem | [Heterogeneous · 103–114](lean/ResidualComplexity/Heterogeneous.lean#L103-L114) |
| [heterogeneous_limit](START_HERE.html#heterogeneous_limit) | theorem | [Heterogeneous · 118–141](lean/ResidualComplexity/Heterogeneous.lean#L118-L141) |
| [coefficient_cap_of_shape](START_HERE.html#coefficient_cap_of_shape) | theorem | [Heterogeneous · 145–160](lean/ResidualComplexity/Heterogeneous.lean#L145-L160) |
| [heterogeneous_model_bound](START_HERE.html#heterogeneous_model_bound) | theorem | [Heterogeneous · 163–178](lean/ResidualComplexity/Heterogeneous.lean#L163-L178) |
| [heterogeneous_eigenvalue](START_HERE.html#heterogeneous_eigenvalue) | theorem | [Heterogeneous · 182–196](lean/ResidualComplexity/Heterogeneous.lean#L182-L196) |
| [heterogeneous_content_bound](START_HERE.html#heterogeneous_content_bound) | theorem | [Heterogeneous · 200–227](lean/ResidualComplexity/Heterogeneous.lean#L200-L227) |
| [vanishing_share](START_HERE.html#vanishing_share) | theorem | [Limits · 19–32](lean/ResidualComplexity/Limits.lean#L19-L32) |
| [predictive_rayleigh](START_HERE.html#predictive_rayleigh) | theorem | [Limits · 35–49](lean/ResidualComplexity/Limits.lean#L35-L49) |
| [isotropic_transport](START_HERE.html#isotropic_transport) | theorem | [Limits · 55–60](lean/ResidualComplexity/Limits.lean#L55-L60) |
| [covariance_factor_on_eigenvector](START_HERE.html#covariance_factor_on_eigenvector) | theorem | [Principal · 19–39](lean/ResidualComplexity/Principal.lean#L19-L39) |
| [principal_space_preserved](START_HERE.html#principal_space_preserved) | theorem | [Principal · 42–58](lean/ResidualComplexity/Principal.lean#L42-L58) |
| [principal_attains](START_HERE.html#principal_attains) | theorem | [Principal · 65–86](lean/ResidualComplexity/Principal.lean#L65-L86) |

## [Proposition 3 · The simple strategy](START_HERE.html#s6)

The test expectation holds the true and fitted coefficients fixed. Consistency of OLS uses a joint limit for the sample Gram matrix and response moments. That law of large numbers is an input.

Paper PDF pp. 13–14, 21. Supplement p. 6.

| Name | Kind | Source |
|---|---|---|
| [test_affine_score](START_HERE.html#test_affine_score) | theorem | [Ridge · 270–295](lean/ResidualComplexity/Ridge.lean#L270-L295) |
| [ridge_signal_noise_decomposition](START_HERE.html#ridge_signal_noise_decomposition) | theorem | [Residual · 13–18](lean/ResidualComplexity/Residual.lean#L13-L18) |
| [hybrid_payoff_linearity](START_HERE.html#hybrid_payoff_linearity) | theorem | [Residual · 22–30](lean/ResidualComplexity/Residual.lean#L22-L30) |
| [hybrid_score_limit](START_HERE.html#hybrid_score_limit) | theorem | [Ridge · 298–304](lean/ResidualComplexity/Ridge.lean#L298-L304) |
| [simple_score_limit](START_HERE.html#simple_score_limit) | theorem | [Ridge · 308–329](lean/ResidualComplexity/Ridge.lean#L308-L329) |
| [score_mapping](START_HERE.html#score_mapping) | theorem | [Timing · 14–27](lean/ResidualComplexity/Timing.lean#L14-L27) |
| [ols_consistency](START_HERE.html#ols_consistency) | theorem | [Timing · 32–48](lean/ResidualComplexity/Timing.lean#L32-L48) |

## [Proposition 3 · Residual ridge](START_HERE.html#s7)

The ridge cross term and centered quadratic term vanish in probability under the stated moments. The normalized mixed trace limit is assumed. Strict inequalities use additional nondegeneracy.

Paper PDF pp. 14, 21. Supplement p. 7.

| Name | Kind | Source |
|---|---|---|
| [ridge_return_of_trace](START_HERE.html#ridge_return_of_trace) | theorem | [RidgeMoment · 197–237](lean/ResidualComplexity/RidgeMoment.lean#L197-L237) |
| [ridgeGram](START_HERE.html#ridgeGram) | definition | [Ridge · 16–18](lean/ResidualComplexity/Ridge.lean#L16-L18) |
| [ridgeFit](START_HERE.html#ridgeFit) | definition | [Ridge · 21–24](lean/ResidualComplexity/Ridge.lean#L21-L24) |
| [ridgeSignal](START_HERE.html#ridgeSignal) | definition | [Ridge · 27–29](lean/ResidualComplexity/Ridge.lean#L27-L29) |
| [ridgeCross](START_HERE.html#ridgeCross) | definition | [Ridge · 32–34](lean/ResidualComplexity/Ridge.lean#L32-L34) |
| [ridge_posDef](START_HERE.html#ridge_posDef) | theorem | [Ridge · 37–41](lean/ResidualComplexity/Ridge.lean#L37-L41) |
| [ridge_score_split](START_HERE.html#ridge_score_split) | theorem | [Ridge · 44–61](lean/ResidualComplexity/Ridge.lean#L44-L61) |
| [ridge_energy_bound](START_HERE.html#ridge_energy_bound) | theorem | [Ridge · 65–82](lean/ResidualComplexity/Ridge.lean#L65-L82) |
| [mixed_linear_moment](START_HERE.html#mixed_linear_moment) | theorem | [Ridge · 85–108](lean/ResidualComplexity/Ridge.lean#L85-L108) |
| [ridge_cross_second_moment](START_HERE.html#ridge_cross_second_moment) | theorem | [Ridge · 112–142](lean/ResidualComplexity/Ridge.lean#L112-L142) |
| [score_tendsto_zero](START_HERE.html#score_tendsto_zero) | theorem | [Ridge · 145–167](lean/ResidualComplexity/Ridge.lean#L145-L167) |
| [score_add_limit](START_HERE.html#score_add_limit) | theorem | [Ridge · 170–188](lean/ResidualComplexity/Ridge.lean#L170-L188) |
| [ridge_cross_vanishes](START_HERE.html#ridge_cross_vanishes) | theorem | [Ridge · 192–226](lean/ResidualComplexity/Ridge.lean#L192-L226) |
| [ridgeTrace](START_HERE.html#ridgeTrace) | definition | [Ridge · 229–231](lean/ResidualComplexity/Ridge.lean#L229-L231) |
| [score_scale_limit](START_HERE.html#score_scale_limit) | theorem | [Ridge · 234–243](lean/ResidualComplexity/Ridge.lean#L234-L243) |
| [ridge_score_limit](START_HERE.html#ridge_score_limit) | theorem | [Ridge · 247–265](lean/ResidualComplexity/Ridge.lean#L247-L265) |
| [ridge_direction_bounds](START_HERE.html#ridge_direction_bounds) | theorem | [RidgeBounds · 14–72](lean/ResidualComplexity/RidgeBounds.lean#L14-L72) |
| [ridge_trace_bounds](START_HERE.html#ridge_trace_bounds) | theorem | [RidgeBounds · 75–104](lean/ResidualComplexity/RidgeBounds.lean#L75-L104) |
| [score_floor_of_events](START_HERE.html#score_floor_of_events) | theorem | [RidgeBounds · 108–121](lean/ResidualComplexity/RidgeBounds.lean#L108-L121) |
| [ridge_trace_strict](START_HERE.html#ridge_trace_strict) | theorem | [RidgeBounds · 126–176](lean/ResidualComplexity/RidgeBounds.lean#L126-L176) |
| [centeredProduct](START_HERE.html#centeredProduct) | definition | [RidgeMoment · 13–15](lean/ResidualComplexity/RidgeMoment.lean#L13-L15) |
| [pairedMoments](START_HERE.html#pairedMoments) | definition | [RidgeMoment · 20–23](lean/ResidualComplexity/RidgeMoment.lean#L20-L23) |
| [centered_quadratic_form](START_HERE.html#centered_quadratic_form) | theorem | [RidgeMoment · 26–38](lean/ResidualComplexity/RidgeMoment.lean#L26-L38) |
| [paired_variance_bound](START_HERE.html#paired_variance_bound) | theorem | [RidgeMoment · 41–63](lean/ResidualComplexity/RidgeMoment.lean#L41-L63) |
| [ridge_filter_contraction](START_HERE.html#ridge_filter_contraction) | theorem | [RidgeMoment · 66–92](lean/ResidualComplexity/RidgeMoment.lean#L66-L92) |
| [ridge_matrix_energy](START_HERE.html#ridge_matrix_energy) | theorem | [RidgeMoment · 95–109](lean/ResidualComplexity/RidgeMoment.lean#L95-L109) |
| [ridge_signal_variance](START_HERE.html#ridge_signal_variance) | theorem | [RidgeMoment · 113–141](lean/ResidualComplexity/RidgeMoment.lean#L113-L141) |
| [score_rescale_limit](START_HERE.html#score_rescale_limit) | theorem | [RidgeMoment · 144–161](lean/ResidualComplexity/RidgeMoment.lean#L144-L161) |
| [ridge_quadratic_concentration](START_HERE.html#ridge_quadratic_concentration) | theorem | [RidgeMoment · 165–192](lean/ResidualComplexity/RidgeMoment.lean#L165-L192) |

## [Remark IA.2 · Omitted signals](START_HERE.html#s8)

A uniform positive lower bound on the observed eigenvalues suffices to control the inverse-weighted trace. In the paired example, small cross covariances still account for a positive fraction of expected predictive variance.

Paper PDF pp. 28–29. Supplement p. 8.

| Name | Kind | Source |
|---|---|---|
| [inverse_weighted_trace](START_HERE.html#inverse_weighted_trace) | theorem | [Extensions · 12–35](lean/ResidualComplexity/Extensions.lean#L12-L35) |
| [observed_block_limit](START_HERE.html#observed_block_limit) | theorem | [Extensions · 39–49](lean/ResidualComplexity/Extensions.lean#L39-L49) |
| [positive_pair](START_HERE.html#positive_pair) | theorem | [Extensions · 52–62](lean/ResidualComplexity/Extensions.lean#L52-L62) |
| [small_cross_large_projection](START_HERE.html#small_cross_large_projection) | theorem | [Extensions · 67–79](lean/ResidualComplexity/Extensions.lean#L67-L79) |
| [common_factor_limit](START_HERE.html#common_factor_limit) | theorem | [Extensions · 83–93](lean/ResidualComplexity/Extensions.lean#L83-L93) |

## [Remark IA.3 · Examples · Spectral limits and optimal timing](START_HERE.html#s9)

The spectral limits hold at each fixed rank. Growing ranks require separate bounds. Optimal timing is a separate calculation over square-integrable exposures. The kernel limit, market spanning and numerical calibrations remain outside Lean.

Paper PDF pp. 12, 29–32. Supplement p. 9.

| Name | Kind | Source |
|---|---|---|
| [finite_rank_capture](START_HERE.html#finite_rank_capture) | theorem | [Limits · 79–87](lean/ResidualComplexity/Limits.lean#L79-L87) |
| [normalized_to_sharpe](START_HERE.html#normalized_to_sharpe) | theorem | [Extensions · 97–101](lean/ResidualComplexity/Extensions.lean#L97-L101) |
| [slope_loss_difference](START_HERE.html#slope_loss_difference) | theorem | [Extensions · 105–113](lean/ResidualComplexity/Extensions.lean#L105-L113) |
| [fixed_rank_limit](START_HERE.html#fixed_rank_limit) | theorem | [Limits · 63–68](lean/ResidualComplexity/Limits.lean#L63-L68) |
| [infinite_bulk_limit](START_HERE.html#infinite_bulk_limit) | theorem | [Limits · 71–75](lean/ResidualComplexity/Limits.lean#L71-L75) |
| [timing_optimum](START_HERE.html#timing_optimum) | theorem | [Timing · 53–67](lean/ResidualComplexity/Timing.lean#L53-L67) |
| [lag_payoff](START_HERE.html#lag_payoff) | theorem | [Timing · 70–80](lean/ResidualComplexity/Timing.lean#L70-L80) |

