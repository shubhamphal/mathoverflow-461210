module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ExtremallyDisconnected

@[expose] public section

set_option maxSynthPendingDepth 3

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal NNReal ZeroAtInfty

universe u

namespace Mathoverflow461210

/-- Predicate that `act : A → F → F` makes a complex Banach space `F` a contractive left Banach
module over a complex Banach algebra `A`. -/
def IsLeftBanachModule {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (act : A → F → F) : Prop :=
  (∀ a b z, act (a + b) z = act a z + act b z) ∧
  (∀ a z w, act a (z + w) = act a z + act a w) ∧
  (∀ (c : ℂ) a z, act (c • a) z = c • act a z) ∧
  (∀ (c : ℂ) a z, act a (c • z) = c • act a z) ∧
  (∀ a b z, act (a * b) z = act a (act b z)) ∧
  (∀ a z, ‖act a z‖ ≤ ‖a‖ * ‖z‖)

/-- Predicate that `act : X → A → X` makes a complex Banach space `X` a contractive right Banach
module over a complex Banach algebra `A`. -/
def IsRightBanachModule {A X : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (act : X → A → X) : Prop :=
  (∀ x y a, act (x + y) a = act x a + act y a) ∧
  (∀ x a b, act x (a + b) = act x a + act x b) ∧
  (∀ (c : ℂ) x a, act (c • x) a = c • act x a) ∧
  (∀ (c : ℂ) x a, act x (c • a) = c • act x a) ∧
  (∀ x a b, act x (a * b) = act (act x a) b) ∧
  (∀ x a, ‖act x a‖ ≤ ‖x‖ * ‖a‖)

/-- Predicate that `act : X → A → X` makes a complex Banach space `X` a bounded (not necessarily
contractive) right Banach module over a complex Banach algebra `A`. -/
def IsBoundedRightBanachModule {A X : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (act : X → A → X) : Prop :=
  (∀ x y a, act (x + y) a = act x a + act y a) ∧
  (∀ x a b, act x (a + b) = act x a + act x b) ∧
  (∀ (c : ℂ) x a, act (c • x) a = c • act x a) ∧
  (∀ (c : ℂ) x a, act x (c • a) = c • act x a) ∧
  (∀ x a b, act x (a * b) = act (act x a) b) ∧
  (∃ K : ℝ, 0 ≤ K ∧ ∀ x a, ‖act x a‖ ≤ K * ‖x‖ * ‖a‖)

/-- A continuous linear operator `ξ : X →L[ℂ] Y` is a morphism of right Banach `A`-modules if it
intertwines the right `A`-actions. -/
def IsRightModuleMorphism {A X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (actX : X → A → X) (actY : Y → A → Y)
    (ξ : X →L[ℂ] Y) : Prop :=
  ∀ x a, ξ (actX x a) = actY (ξ x) a

/-- Projective cross-norm on the algebraic tensor product `X ⊗[ℂ] F`. -/
noncomputable def projCrossNorm (X F : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (t : TensorProduct ℂ X F) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (x : Fin n → X) (z : Fin n → F),
    t = ∑ i, TensorProduct.tmul ℂ (x i) (z i) ∧ r = ∑ i, ‖x i‖ * ‖z i‖}

/-- The `A`-balancing subspace of `X ⊗[ℂ] F`, spanned by `(x · a) ⊗ z - x ⊗ (a · z)`. -/
def balancingSubmodule {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F) :
    Submodule ℂ (TensorProduct ℂ X F) :=
  Submodule.span ℂ {t | ∃ (x : X) (a : A) (z : F),
    t = TensorProduct.tmul ℂ (actX x a) z - TensorProduct.tmul ℂ x (actF a z)}

/-- The `A`-module projective tensor seminorm on `X ⊗[ℂ] F`, i.e., the quotient of `projCrossNorm`
modulo `balancingSubmodule actX actF`. -/
noncomputable def modProjTensorNorm {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (t : TensorProduct ℂ X F) : ℝ :=
  sInf {r : ℝ | ∃ b ∈ balancingSubmodule actX actF, r = projCrossNorm X F (t - b)}

/-- Predicate characterizing the completed Banach module projective tensor product `X ⊗̂_A F` as a
complete normed space `T` equipped with a dense-range linear map `ι : X ⊗[ℂ] F →ₗ[ℂ] T` realizing
`modProjTensorNorm actX actF`. -/
def IsModuleProjectiveTensor {A X F : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actX : X → A → X) (actF : A → F → F)
    (T : Type u) [NormedAddCommGroup T] [NormedSpace ℂ T]
    (ι : TensorProduct ℂ X F →ₗ[ℂ] T) : Prop :=
  CompleteSpace T ∧ DenseRange ι ∧ ∀ t, ‖ι t‖ = modProjTensorNorm actX actF t

/-- Strict (topological) flatness of a left Banach `A`-module `(F, actF)`: for every isometric
morphism `ξ : X → Y` of contractive right Banach `A`-modules, the induced continuous linear
operator `ξ ⊗̂_A 1_F : X ⊗̂_A F → Y ⊗̂_A F` is bounded below. -/
def IsStrictlyFlat {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (TX : Type u) [NormedAddCommGroup TX] [NormedSpace ℂ TX]
    (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX), IsModuleProjectiveTensor actX actF TX ιX →
  ∀ (TY : Type u) [NormedAddCommGroup TY] [NormedSpace ℂ TY]
    (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY), IsModuleProjectiveTensor actY actF TY ιY →
  ∃ (op : TX →L[ℂ] TY) (c : ℝ),
    (∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) ∧
    0 < c ∧ ∀ u : TX, c * ‖u‖ ≤ ‖op u‖

/-- Strict flatness tested against all bounded (not necessarily contractive) right Banach
`A`-modules. -/
def IsStrictlyFlatBounded {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsBoundedRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsBoundedRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (TX : Type u) [NormedAddCommGroup TX] [NormedSpace ℂ TX]
    (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX), IsModuleProjectiveTensor actX actF TX ιX →
  ∀ (TY : Type u) [NormedAddCommGroup TY] [NormedSpace ℂ TY]
    (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY), IsModuleProjectiveTensor actY actF TY ιY →
  ∃ op : TX →L[ℂ] TY, ∃ c : ℝ,
    (∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) ∧
    0 < c ∧ ∀ u : TX, c * ‖u‖ ≤ ‖op u‖

/-- Metric flatness of a left Banach `A`-module `(F, actF)`: for every isometric morphism
`ξ : X → Y` of contractive right Banach `A`-modules, the induced operator
`ξ ⊗̂_A 1_F : X ⊗̂_A F → Y ⊗̂_A F` is an isometry. -/
def IsMetricallyFlat {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (TX : Type u) [NormedAddCommGroup TX] [NormedSpace ℂ TX]
    (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX), IsModuleProjectiveTensor actX actF TX ιX →
  ∀ (TY : Type u) [NormedAddCommGroup TY] [NormedSpace ℂ TY]
    (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY), IsModuleProjectiveTensor actY actF TY ιY →
  ∃ op : TX →L[ℂ] TY,
    (∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) ∧
    Isometry op

/-- Strict (topological) injectivity of a right Banach `A`-module `(J, actJ)` with extension
constant at most `C`: every bounded right `A`-module morphism `φ : X → J` extends along every
isometric morphism `ξ : X → Y` of contractive right Banach `A`-modules to `ψ : Y → J` with
`‖ψ‖ ≤ C * ‖φ‖`. -/
def IsStrictlyInjectiveWith {A J : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup J] [NormedSpace ℂ J] (actJ : J → A → J) (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (φ : X →L[ℂ] J), IsRightModuleMorphism actX actJ φ →
    ∃ ψ : Y →L[ℂ] J, IsRightModuleMorphism actY actJ ψ ∧ ψ.comp ξ = φ ∧ ‖ψ‖ ≤ C * ‖φ‖

/-- Strict (topological) injectivity of a right Banach `A`-module `(J, actJ)`: every bounded right
`A`-module morphism `φ : X → J` extends along every isometric morphism `ξ : X → Y` of contractive
right Banach `A`-modules to a bounded right `A`-module morphism `ψ : Y → J`. -/
def IsStrictlyInjective {A J : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup J] [NormedSpace ℂ J] (actJ : J → A → J) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (actX : X → A → X), IsRightBanachModule actX →
  ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (actY : Y → A → Y), IsRightBanachModule actY →
  ∀ (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ → Isometry ξ →
  ∀ (φ : X →L[ℂ] J), IsRightModuleMorphism actX actJ φ →
    ∃ ψ : Y →L[ℂ] J, IsRightModuleMorphism actY actJ ψ ∧ ψ.comp ξ = φ

/-- Metric injectivity of a right Banach `A`-module `(J, actJ)`: norm-preserving extension
(`C = 1`). -/
def IsMetricallyInjective {A J : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup J] [NormedSpace ℂ J] (actJ : J → A → J) : Prop :=
  IsStrictlyInjectiveWith actJ 1

/-- Optimal uniform extension constant `inj_A(J)` of a strictly injective right Banach
`A`-module. -/
noncomputable def strictInjectivityConst {A J : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup J] [NormedSpace ℂ J] (actJ : J → A → J) : ℝ :=
  sInf {C : ℝ | IsStrictlyInjectiveWith actJ C}

/-- Predicate that `actR` is the canonical dual right `A`-action `(φ · a)(z) = φ(a · z)` on the
topological dual `StrongDual ℂ F` of a left Banach `A`-module `(F, actF)`. -/
def IsDualRightAction {A F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (actF : A → F → F) (actR : StrongDual ℂ F → A → StrongDual ℂ F) : Prop :=
  ∀ (φ : StrongDual ℂ F) (a : A) (z : F), actR φ a z = φ (actF a z)

/-- Strict injectivity of the dual right Banach `A`-module `F*`. -/
def IsStrictlyInjectiveDual {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∃ actR : StrongDual ℂ F → A → StrongDual ℂ F,
    IsDualRightAction actF actR ∧ IsRightBanachModule actR ∧ IsStrictlyInjective actR

/-- Metric injectivity of the dual right Banach `A`-module `F*`. -/
def IsMetricallyInjectiveDual {A F : Type u} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : Prop :=
  ∃ actR : StrongDual ℂ F → A → StrongDual ℂ F,
    IsDualRightAction actF actR ∧ IsRightBanachModule actR ∧ IsMetricallyInjective actR

/-- Optimal uniform extension constant `inj_A(F*)` of the dual right Banach `A`-module `F*`. -/
noncomputable def dualStrictInjectivityConst {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) : ℝ :=
  sInf {C : ℝ | ∃ actR : StrongDual ℂ F → A → StrongDual ℂ F,
    IsDualRightAction actF actR ∧ IsRightBanachModule actR ∧ IsStrictlyInjectiveWith actR C}

/-- Canonical evaluation of `f ∈ C₀(S, ℂ)` on the one-point compactification `OnePoint S`, mapping
the point at infinity to `0`. -/
noncomputable def onePointEval {S : Type u} [TopologicalSpace S] (f : C₀(S, ℂ)) : OnePoint S → ℂ
  | none => 0
  | some s => f s

/-- Pointwise left Banach `C₀(S, ℂ)`-module action on `L_∞(S, μ) = Lp ℂ ∞ μ`. -/
noncomputable def c0LinftyAction {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) (f : C₀(S, ℂ)) (g : Lp ℂ ∞ μ) : Lp ℂ ∞ μ :=
  (BoundedContinuousFunction.memLp_top (μ := μ) f.toBCF).toLp f.toBCF • g

/-- Pullback left Banach `C₀(S, ℂ)`-module action on `C(Ω, ℂ)` along a continuous map
`π : C(Ω, OnePoint S)`. -/
noncomputable def c0PullbackAction {S Ω : Type u} [TopologicalSpace S] [T2Space S]
    [TopologicalSpace Ω] (π : C(Ω, OnePoint S)) (f : C₀(S, ℂ)) (h : C(Ω, ℂ)) : C(Ω, ℂ) :=
  (OnePoint.continuousMapMk f.toContinuousMap 0
    (@coclosedCompact_eq_cocompact S _ _ ▸ zero_at_infty f)).comp π * h

/-- Predicate that a point `s ∈ S` has local essential `μ`-multiplicity at least `n`: there exist
`n` pairwise disjoint measurable subsets of `S` each having positive `μ`-measure in every open
neighborhood of `s`. -/
def HasMultiplicityAtLeast {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (s : S) (n : ℕ) : Prop :=
  ∃ E : Fin n → Set S,
    (∀ j, MeasurableSet (E j)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    ∀ j (U : Set S), IsOpen U → s ∈ U → 0 < μ (E j ∩ U)

/-- Local essential multiplicity `m_μ(s) ∈ ℕ∞` of `μ` at `s ∈ S`. -/
noncomputable def essentialMultiplicity {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (s : S) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ n : ℕ, m = n ∧ HasMultiplicityAtLeast μ s n}

/-- Predicate that `μ` has essential multiplicity at least `n` at infinity: there exist `n`
pairwise disjoint measurable subsets of `S` each retaining positive `μ`-measure outside every
compact subset of `S`. -/
def HasInftyMultiplicityAtLeast {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    (μ : Measure S) (n : ℕ) : Prop :=
  ∃ E : Fin n → Set S,
    (∀ j, MeasurableSet (E j)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧
    ∀ j (L : Set S), IsCompact L → 0 < μ (E j \ L)

/-- Essential multiplicity `m_μ(∞) ∈ ℕ∞` of `μ` at infinity. -/
noncomputable def essentialMultiplicityAtInfty {S : Type u} [TopologicalSpace S]
    [MeasurableSpace S] (μ : Measure S) : ℕ∞ :=
  sSup {m : ℕ∞ | ∃ n : ℕ, m = n ∧ HasInftyMultiplicityAtLeast μ n}

/-- The Gelfand character spectrum of the commutative Banach algebra `L_∞(S, μ)`, realized inside
`StrongDual ℂ (Lp ℂ ∞ μ)` as the set of nonzero multiplicative continuous linear functionals. -/
def linftySpectrum {S : Type u} [MeasurableSpace S] (μ : Measure S) :
    Set (StrongDual ℂ (Lp ℂ ∞ μ)) :=
  {ω | ω ≠ 0 ∧ ∀ g₁ g₂ : Lp ℂ ∞ μ, ω (g₁ • g₂) = ω g₁ * ω g₂}

/-- The fiber over `p ∈ OnePoint S` of the canonical projection from `linftySpectrum μ` to the
one-point compactification `S^+`. -/
def linftyGelfandFiber {S : Type u} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) (p : OnePoint S) :
    Set (StrongDual ℂ (Lp ℂ ∞ μ)) :=
  {ω ∈ linftySpectrum μ |
    ∀ (f : C₀(S, ℂ)) (g : Lp ℂ ∞ μ), ω (c0LinftyAction μ f g) = onePointEval f p * ω g}

/-- The Rutovitz complex projection constant `γ_ℂ(n)` of `ℓ_1^n(ℂ)`, equal to the Steinhaus mean
`∫_{[0, 1]^n} ‖∑_{j < n} exp(2π i θ_j)‖ dθ`. -/
noncomputable def rutovitzConst (n : ℕ) : ℝ :=
  ∫ θ : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1),
    ‖∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * (θ j : ℂ))‖

/-- Existence and functoriality of the completed Banach module projective tensor product `X ⊗̂_A F`:
every pair `(X, F)` admits a completed module projective tensor product, and every right module
morphism `ξ : X → Y` induces a unique continuous linear operator `ξ ⊗̂_A 1_F : X ⊗̂_A F → Y ⊗̂_A F`
of norm at most `‖ξ‖`. -/
theorem exists_moduleProjectiveTensor_and_operator {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] (actF : A → F → F) :
    (∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X] (actX : X → A → X),
      ∃ (T : Type u) (_ : NormedAddCommGroup T) (_ : NormedSpace ℂ T)
        (ι : TensorProduct ℂ X F →ₗ[ℂ] T), IsModuleProjectiveTensor actX actF T ι) ∧
    (∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℂ X]
      [NormedAddCommGroup Y] [NormedSpace ℂ Y] (actX : X → A → X) (actY : Y → A → Y)
      (ξ : X →L[ℂ] Y), IsRightModuleMorphism actX actY ξ →
      ∀ (TX : Type u) [NormedAddCommGroup TX] [NormedSpace ℂ TX]
        (ιX : TensorProduct ℂ X F →ₗ[ℂ] TX), IsModuleProjectiveTensor actX actF TX ιX →
      ∀ (TY : Type u) [NormedAddCommGroup TY] [NormedSpace ℂ TY]
        (ιY : TensorProduct ℂ Y F →ₗ[ℂ] TY), IsModuleProjectiveTensor actY actF TY ιY →
      ∃! op : TX →L[ℂ] TY,
        ∀ x z, op (ιX (TensorProduct.tmul ℂ x z)) = ιY (TensorProduct.tmul ℂ (ξ x) z)) := by
  sorry

/-- Duality between strict flatness of a left Banach `A`-module `F` and strict injectivity of its
topological dual `F*`, together with existence of a finite uniform extension constant attaining
`dualStrictInjectivityConst actF`. -/
theorem strictlyFlat_iff_dual_strictlyInjective {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F} (hF : IsLeftBanachModule actF) :
    (IsStrictlyFlat actF ↔ IsStrictlyInjectiveDual actF) ∧
    (IsStrictlyFlat actF → ∃ actR : StrongDual ℂ F → A → StrongDual ℂ F,
      IsDualRightAction actF actR ∧ IsRightBanachModule actR ∧
      IsStrictlyInjectiveWith actR (dualStrictInjectivityConst actF)) := by
  sorry

/-- Duality between metric flatness of a left Banach `A`-module `F` and metric injectivity of its
topological dual `F*`, together with the characterization `inj_A(F*) = 1` whenever `F` is
nontrivial. -/
theorem metricallyFlat_iff_dual_metricallyInjective {A F : Type u} [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [NormedAddCommGroup F] [NormedSpace ℂ F] {actF : A → F → F}
    (hF : IsLeftBanachModule actF) :
    (IsMetricallyFlat actF ↔ IsMetricallyInjectiveDual actF) ∧
    (Nontrivial F → (IsMetricallyFlat actF ↔
      IsStrictlyInjectiveDual actF ∧ dualStrictInjectivityConst actF = 1)) := by
  sorry

/-- Properties and exact small-`n` evaluations of the Rutovitz constant `γ_ℂ(n)`:
`γ_ℂ(0) = 0`, `γ_ℂ(1) = 1`, `γ_ℂ(2) = 4 / π > 1`, and for all `n ≥ 1`,
`√(n² / (2n - 1)) ≤ γ_ℂ(n) ≤ √n` (in particular `√(n / 2) < γ_ℂ(n)`). -/
theorem rutovitzConst_values_and_bounds :
    rutovitzConst 0 = 0 ∧
    rutovitzConst 1 = 1 ∧
    rutovitzConst 2 = 4 / Real.pi ∧
    1 < rutovitzConst 2 ∧
    ∀ n : ℕ, 1 ≤ n →
      Real.sqrt ((n : ℝ) ^ 2 / (2 * (n : ℝ) - 1)) ≤ rutovitzConst n ∧
      Real.sqrt ((n : ℝ) / 2) < rutovitzConst n ∧
      rutovitzConst n ≤ Real.sqrt (n : ℝ) := by
  sorry

/-- **Theorem 5 (Pullback module criterion and quantitative injectivity bounds).**
For a locally compact Hausdorff space `S`, a compact Hausdorff space `Ω`, and a continuous map
`π : C(Ω, OnePoint S)`, the pullback left Banach `C₀(S, ℂ)`-module `C(Ω, ℂ)` is strictly flat
(over contractive or arbitrary bounded right Banach `C₀(S, ℂ)`-modules, and equivalently has
strictly injective dual) if and only if the fiber cardinalities `(π ⁻¹' {p}).encard` are uniformly
bounded over `p ∈ OnePoint S`. Moreover, when every fiber has cardinality at most `N` and some
fiber has cardinality at least `N`,
`rutovitzConst N ≤ dualStrictInjectivityConst (c0PullbackAction π) ≤ 3 * N`, improving to `≤ N`
when `OnePoint.infty ∉ Set.range π`, and strengthening the lower bound to
`max 2 (rutovitzConst N)` when `OnePoint.infty ∈ Set.range π` and `Nonempty S`. -/
theorem continuousMap_strictlyFlat_iff_boundedFibers {S Ω : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
    (π : C(Ω, OnePoint S)) :
    ([IsStrictlyFlat (c0PullbackAction π),
      IsStrictlyFlatBounded (c0PullbackAction π),
      IsStrictlyInjectiveDual (c0PullbackAction π),
      ∃ N : ℕ, ∀ p : OnePoint S, (π ⁻¹' {p}).encard ≤ (N : ℕ∞)].TFAE) ∧
    (∀ N : ℕ, (∀ p : OnePoint S, (π ⁻¹' {p}).encard ≤ (N : ℕ∞)) →
      dualStrictInjectivityConst (c0PullbackAction π) ≤ 3 * (N : ℝ) ∧
      (OnePoint.infty ∉ Set.range π →
        dualStrictInjectivityConst (c0PullbackAction π) ≤ (N : ℝ))) ∧
    (∀ N : ℕ, (∃ p : OnePoint S, (N : ℕ∞) ≤ (π ⁻¹' {p}).encard) →
      IsStrictlyFlat (c0PullbackAction π) →
      rutovitzConst N ≤ dualStrictInjectivityConst (c0PullbackAction π)) ∧
    (Nonempty S → OnePoint.infty ∈ Set.range π → IsStrictlyFlat (c0PullbackAction π) →
      2 ≤ dualStrictInjectivityConst (c0PullbackAction π)) := by
  sorry

/-- **Theorem 6 (Pointwise finiteness fails for general pullback modules `C(Ω, ℂ)`).**
There exist a compact Hausdorff space `S`, a compact Hausdorff space `Ω`, and a surjective
continuous map `π : C(Ω, OnePoint S)` with `OnePoint.infty ∉ Set.range π` such that every fiber
`π ⁻¹' {p}` is finite, yet `C(Ω, ℂ)` is NOT strictly flat over `C₀(S, ℂ)`. This contrasts sharply
with `L_∞(S, μ)`, where pointwise finiteness automatically implies uniform boundedness. -/
theorem continuousMap_pointwiseFinite_not_strictlyFlat :
    ∃ (S Ω : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (_ : TopologicalSpace Ω) (_ : T2Space Ω) (_ : CompactSpace Ω)
      (π : C(Ω, OnePoint S)),
      (OnePoint.infty ∉ Set.range π) ∧
      (∀ p : OnePoint S, (π ⁻¹' {p}).Finite) ∧
      (∀ N : ℕ, ∃ s : S, (N : ℕ∞) ≤ (π ⁻¹' {(s : OnePoint S)}).encard) ∧
      ¬ IsStrictlyFlat (c0PullbackAction π) := by
  sorry

/-- **Theorem 7 (Exact identification of essential multiplicities with Gelfand fiber sizes).**
For every finite regular Borel measure `μ` on a locally compact Hausdorff space `S`, `m_μ(s)` equals
the cardinality of the Gelfand fiber `linftyGelfandFiber μ s` over every `s ∈ S`, `m_μ(∞)` equals
the cardinality of `linftyGelfandFiber μ OnePoint.infty`, `m_μ(s) = 0 ↔ s ∉ supp(μ)`, and
`m_μ(∞) = 0 ↔ supp(μ)` is compact. -/
theorem essentialMultiplicity_eq_gelfandFiber_encard {S : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] :
    (∀ s : S, essentialMultiplicity μ s = (linftyGelfandFiber μ s).encard) ∧
    (essentialMultiplicityAtInfty μ = (linftyGelfandFiber μ OnePoint.infty).encard) ∧
    (∀ s : S, essentialMultiplicity μ s = 0 ↔ s ∉ μ.support) ∧
    (essentialMultiplicityAtInfty μ = 0 ↔ IsCompact μ.support) := by
  sorry

/-- **Theorem 8 (Automatic uniform boundedness and sequential criterion for essential
multiplicity).** For any Borel measure `μ` on a locally compact Hausdorff space `S`, pointwise
finiteness of `m_μ` on `S ∪ {∞}` automatically implies uniform boundedness on `S ∪ {∞}`, and both
are equivalent to the absence of an infinite pairwise disjoint sequence of measurable subsets of `S`
all accumulating in `μ`-measure at a single point `s ∈ S` or all escaping every compact `L ⊆ S`. -/
theorem essentialMultiplicity_automatic_uniform_bound {S : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) :
    [(∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤,
     ∃ N : ℕ, (∀ s : S, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
       essentialMultiplicityAtInfty μ ≤ (N : ℕ∞),
     ¬ ∃ D : ℕ → Set S, (∀ k, MeasurableSet (D k)) ∧
       Pairwise (fun i j => Disjoint (D i) (D j)) ∧
       ((∃ s : S, ∀ k (U : Set S), IsOpen U → s ∈ U → 0 < μ (D k ∩ U)) ∨
        (∀ k (L : Set S), IsCompact L → 0 < μ (D k \ L)))].TFAE := by
  sorry

/-- **Theorem 9 (Complete characterization of strict flatness of `L_∞(S, μ)` over `C_0(S)` —
resolution of MathOverflow Question 461210 and the topological flatness classification in
`arXiv:2203.09765v1`, Section 3.3, Table 2).** For any locally compact Hausdorff space `S` and any
finite regular Borel measure `μ` on `S`, the following seven conditions are equivalent:
1. `L_∞(S, μ)` is strictly flat over `C_0(S)` (against contractive right Banach `C_0(S)`-modules);
2. `L_∞(S, μ)` is strictly flat over `C_0(S)` (against all bounded right Banach `C_0(S)`-modules);
3. the dual right Banach `C_0(S)`-module `L_∞(S, μ)*` is strictly injective;
4. `m_μ(s) < ∞` for every `s ∈ S` and `m_μ(∞) < ∞`;
5. there exists `N ∈ ℕ` with `m_μ(s) ≤ N` for every `s ∈ S` and `m_μ(∞) ≤ N`;
6. every fiber of the canonical map `linftySpectrum μ → S⁺` is finite;
7. the fiber cardinalities of `linftySpectrum μ → S⁺` are uniformly bounded by some `N ∈ ℕ`. -/
theorem mathoverflow_461210 {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] :
    [IsStrictlyFlat (c0LinftyAction μ),
     IsStrictlyFlatBounded (c0LinftyAction μ),
     IsStrictlyInjectiveDual (c0LinftyAction μ),
     (∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤,
     ∃ N : ℕ, (∀ s : S, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
       essentialMultiplicityAtInfty μ ≤ (N : ℕ∞),
     ∀ p : OnePoint S, (linftyGelfandFiber μ p).Finite,
     ∃ N : ℕ, ∀ p : OnePoint S, (linftyGelfandFiber μ p).encard ≤ (N : ℕ∞)].TFAE := by
  sorry

/-- **Theorem 10 (Intrinsic criterion for strict flatness of `L_∞(S, μ)` over `C_0(S)`).**
For any locally compact Hausdorff space `S` and any finite regular Borel measure `μ` on `S`, the
left Banach `C_0(S)`-module `L_∞(S, μ)` is strictly flat if and only if `m_μ(s) < ∞` for every
`s ∈ S` and `m_μ(∞) < ∞`. -/
theorem linfty_strictlyFlat_iff {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] :
    IsStrictlyFlat (c0LinftyAction μ) ↔
      (∀ s : S, essentialMultiplicity μ s < ⊤) ∧ essentialMultiplicityAtInfty μ < ⊤ := by
  sorry

/-- **Theorem 11 (Sharp quantitative strict-injectivity constant bounds for `L_∞(S, μ)*`).**
If `N = max(sup_{s ∈ S} m_μ(s), m_μ(∞))` satisfies `1 ≤ N < ∞`, then
`√(N² / (2N - 1)) ≤ γ_ℂ(N) ≤ inj_{C_0(S)}(L_∞(S, μ)*) ≤ 3 N`, improved to `≤ N` when `supp(μ)` is
compact and bounded below by `max(2, γ_ℂ(N))` when `supp(μ)` is non-compact. -/
theorem linfty_strictInjectivityConst_bounds {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] {N : ℕ} (hN : 1 ≤ N)
    (hupper : (∀ s : S, essentialMultiplicity μ s ≤ (N : ℕ∞)) ∧
      essentialMultiplicityAtInfty μ ≤ (N : ℕ∞))
    (hattain : (∃ s : S, (N : ℕ∞) ≤ essentialMultiplicity μ s) ∨
      (N : ℕ∞) ≤ essentialMultiplicityAtInfty μ) :
    Real.sqrt ((N : ℝ) ^ 2 / (2 * (N : ℝ) - 1)) ≤ rutovitzConst N ∧
    rutovitzConst N ≤ dualStrictInjectivityConst (c0LinftyAction μ) ∧
    dualStrictInjectivityConst (c0LinftyAction μ) ≤ 3 * (N : ℝ) ∧
    (IsCompact μ.support → dualStrictInjectivityConst (c0LinftyAction μ) ≤ (N : ℝ)) ∧
    (¬ IsCompact μ.support →
      max 2 (rutovitzConst N) ≤ dualStrictInjectivityConst (c0LinftyAction μ)) := by
  sorry

/-- **Theorem 12 (Complete characterization of metric flatness of `L_∞(S, μ)` over `C_0(S)` —
resolution of the open metric flatness classification in `arXiv:2203.09765v1`, Section 3.3,
Table 1).** For any locally compact Hausdorff space `S` and any nonzero finite regular Borel measure
`μ` on `S`, the following four conditions are equivalent:
1. `L_∞(S, μ)` is metrically flat over `C_0(S)`;
2. the dual right Banach `C_0(S)`-module `L_∞(S, μ)*` is metrically injective;
3. `supp(μ)` is compact and `m_μ(s) ≤ 1` for every `s ∈ S`;
4. `supp(μ)` is compact and every `g ∈ L_∞(S, μ)` agrees `μ`-almost everywhere with a function
   `f ∈ C_0(S)` satisfying `‖f‖ = ‖g‖` (equivalently, restriction yields a surjective isometric
   identification `C(supp(μ)) ≅ L_∞(S, μ)`). -/
theorem linfty_metricallyFlat_iff {S : Type u} [TopologicalSpace S] [T2Space S]
    [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] (hμ : μ ≠ 0) :
    [IsMetricallyFlat (c0LinftyAction μ),
     IsMetricallyInjectiveDual (c0LinftyAction μ),
     IsCompact μ.support ∧ ∀ s : S, essentialMultiplicity μ s ≤ 1,
     IsCompact μ.support ∧ ∀ g : Lp ℂ ∞ μ, ∃ f : C₀(S, ℂ),
       ‖f‖ = ‖g‖ ∧ (f : S → ℂ) =ᵐ[μ] g].TFAE := by
  sorry

/-- **Theorem 13 (Punctured Stone-Čech counterexamples with non-compact support).**
For every integer `r ≥ 1`, removing `r` distinct free ultrafilters from `βℕ` yields a locally
compact Hausdorff space `S` and a regular Borel probability measure `μ` of full non-compact support
with `m_μ(s) = 1` for all `s ∈ S` and `m_μ(∞) = r`, so `L_∞(S, μ)` is strictly flat (yet not
metrically flat) over `C_0(S)` with `max(2, γ_ℂ(r)) ≤ inj_{C_0(S)}(L_∞(S, μ)*) ≤ 3 r`. This refutes
compact-support necessity for strict flatness of `L_∞(S, μ)` over `C_0(S)`. -/
theorem punctured_stoneCech_strictlyFlat_noncompact_support (r : ℕ) (hr : 1 ≤ r) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : LocallyCompactSpace S)
      (_ : MeasurableSpace S) (_ : BorelSpace S) (μ : Measure S),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ μ.support = Set.univ ∧ ¬ IsCompact μ.support ∧
      (∀ s : S, essentialMultiplicity μ s = 1) ∧
      essentialMultiplicityAtInfty μ = (r : ℕ∞) ∧
      IsStrictlyFlat (c0LinftyAction μ) ∧
      ¬ IsMetricallyFlat (c0LinftyAction μ) ∧
      max 2 (rutovitzConst r) ≤ dualStrictInjectivityConst (c0LinftyAction μ) ∧
      dualStrictInjectivityConst (c0LinftyAction μ) ≤ 3 * (r : ℝ) := by
  sorry

/-- **Theorem 14 (Restoration of compact support under `σ`-compactness).**
For any locally compact Hausdorff space `S` and any finite regular Borel measure `μ` on `S` whose
support `supp(μ)` is `σ`-compact (in particular, whenever `S` is `σ`-compact), strict flatness of
`L_∞(S, μ)` over `C_0(S)` implies that `supp(μ)` is compact. -/
theorem compact_support_of_strictlyFlat_sigmaCompact {S : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular]
    (hσ : IsSigmaCompact μ.support) (hflat : IsStrictlyFlat (c0LinftyAction μ)) :
    IsCompact μ.support := by
  sorry

/-- **Theorem 15 (Collapsed Stone-Čech examples realizing every finite multiplicity `N ≥ 2` without
algebra isomorphism to `C_0(K)`).** For every integer `N ≥ 2`, collapsing `N` distinct free
ultrafilters in `βℕ` to a single point `s0` produces a compact Hausdorff space `K` and a regular
Borel probability measure `μ` of full support with `m_μ(s0) = N`, `m_μ(s) = 1` for all `s ≠ s0`, and
`m_μ(∞) = 0`, such that `L_∞(K, μ)` is strictly flat (and not metrically flat) over `C_0(K)` with
`γ_ℂ(N) ≤ inj_{C_0(K)}(L_∞(K, μ)*) ≤ N`, while `K` is not extremally disconnected and `L_∞(K, μ)`
admits no complex algebra isomorphism with `C_0(K)`. -/
theorem collapsed_stoneCech_strictlyFlat_not_cstarIso (N : ℕ) (hN : 2 ≤ N) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K)
      (_ : MeasurableSpace K) (_ : BorelSpace K) (μ : Measure K) (s0 : K),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ μ.support = Set.univ ∧
      essentialMultiplicity μ s0 = (N : ℕ∞) ∧
      (∀ s : K, s ≠ s0 → essentialMultiplicity μ s = 1) ∧
      essentialMultiplicityAtInfty μ = 0 ∧
      IsStrictlyFlat (c0LinftyAction μ) ∧
      ¬ IsMetricallyFlat (c0LinftyAction μ) ∧
      rutovitzConst N ≤ dualStrictInjectivityConst (c0LinftyAction μ) ∧
      dualStrictInjectivityConst (c0LinftyAction μ) ≤ (N : ℝ) ∧
      ¬ ExtremallyDisconnected K ∧
      ¬ ∃ e : C₀(K, ℂ) ≃ₗ[ℂ] Lp ℂ ∞ μ, ∀ f₁ f₂ : C₀(K, ℂ), e (f₁ * f₂) = e f₁ • e f₂ := by
  sorry

/-- **Theorem 16 (First-countable and metrizable collapse to finite support).**
If `S` is a first-countable (in particular, metrizable) locally compact Hausdorff space and `μ` is a
finite regular Borel measure on `S`, then strict flatness of `L_∞(S, μ)` over `C_0(S)`, metric
flatness of `L_∞(S, μ)` over `C_0(S)`, and finiteness of `supp(μ)` are all equivalent. -/
theorem strictlyFlat_iff_finite_support_of_firstCountable {S : Type u} [TopologicalSpace S]
    [T2Space S] [LocallyCompactSpace S] [FirstCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) [IsFiniteMeasure μ] [μ.Regular] :
    [IsStrictlyFlat (c0LinftyAction μ),
     IsMetricallyFlat (c0LinftyAction μ),
     μ.support.Finite].TFAE := by
  sorry

/-- **Theorem 17 (Non-flatness of classical non-atomic and countable atomic measures).**
Strict flatness of `L_∞(S, μ)` over `C_0(S)` fails for: (1) Lebesgue measure on `[0, 1]`;
(2) a regular Borel probability measure supported on `ℕ` inside its one-point compactification
`ℕ ∪ {∞}`; and (3) a full-support regular Borel probability measure on discrete `ℕ`. -/
theorem classical_measures_not_strictlyFlat :
    (∃ μI : Measure (Set.Icc (0 : ℝ) 1),
      μI = Measure.comap Subtype.val volume ∧
      IsProbabilityMeasure μI ∧ μI.Regular ∧ ¬ IsStrictlyFlat (c0LinftyAction μI)) ∧
    (∃ (_ : MeasurableSpace (OnePoint ℕ)) (_ : BorelSpace (OnePoint ℕ))
      (μ : Measure (OnePoint ℕ)),
      IsProbabilityMeasure μ ∧ μ.Regular ∧ ¬ IsStrictlyFlat (c0LinftyAction μ)) ∧
    (∃ μ : Measure ℕ,
      IsProbabilityMeasure μ ∧ μ.Regular ∧ ¬ IsStrictlyFlat (c0LinftyAction μ)) := by
  sorry

end Mathoverflow461210

end
