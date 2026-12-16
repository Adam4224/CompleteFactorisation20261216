module

public import AbelStairs
public import HolomorphicDiscLog

@[expose] public section

/-! Astra 6.2. The canonical continuation of a nonprincipal Dirichlet
character via its bounded summatory function. -/
noncomputable section
namespace CharacterAbel
open Finset Complex Metric Filter CharacterPhases AbelKernel AbelStairs
open scoped BigOperators Topology Classical LSeries.notation

theorem period {m : ℕ} (mp : 0<m) (χ : Character m) (non : χ≠1) :
    (∑n∈range m,χ ((n+1:ℕ):ZMod m))=0 := by
  haveI : NeZero m := ⟨mp.ne'⟩
  have ran : (univ : Finset (ZMod m)).image ZMod.val=range m := by
    ext n
    simp only [mem_image,mem_univ,true_and,mem_range]
    exact ⟨fun ⟨z,h⟩ => h ▸ ZMod.val_lt z,
      fun hn => ⟨(n:ZMod m),ZMod.val_natCast_of_lt hn⟩⟩
  have plain : (∑n∈range m,χ (n:ZMod m))=0 := by
    rw [←ran,sum_image (fun x _ y _ e => ZMod.val_injective m e)]
    simp only [ZMod.natCast_zmod_val]
    exact MulChar.sum_eq_zero_of_ne_one non
  have shift := (sum_range_succ' (fun n : ℕ => χ (n:ZMod m)) m).symm.trans
    (sum_range_succ (fun n : ℕ => χ (n:ZMod m)) m)
  simp only [plain,zero_add,Nat.cast_zero,ZMod.natCast_self] at shift
  exact add_right_cancel (shift.trans (zero_add _).symm)

theorem bounded {m : ℕ} (mp : 0<m) (χ : Character m) (non : χ≠1) (x : ℝ) :
    ‖stairs ((χ ·) : ℕ→ℂ) x‖≤(m:ℝ) := by
  let f := fun n : ℕ => χ ((n+1:ℕ):ZMod m)
  have block (k : ℕ) : ∀r : ℕ,(∑n∈range (m*k+r),f n)=∑n∈range r,f n := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro r
      rw [Nat.mul_succ,Nat.add_assoc,ih,sum_range_add,show ∑n∈range m,f n=0 from period mp χ non,zero_add]
      apply sum_congr rfl;intro n _
      simp [f,Nat.cast_add,ZMod.natCast_self]
  let n := ⌊x⌋₊
  change ‖∑k∈range n,f k‖≤_
  conv_lhs => rw [←Nat.div_add_mod n m,block]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun a _ => χ.norm_le_one _)).trans
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast (Nat.mod_lt n mp).le

def continued {m : ℕ} (χ : Character m) (s : ℂ) := s*transform (stairs ((χ ·) : ℕ→ℂ)) s

theorem regular {m : ℕ} (mp : 0<m) (χ : Character m) (non : χ≠1) {s : ℂ} (hs : 0<s.re) :
    DifferentiableAt ℂ (continued χ) s :=
  differentiableAt_id.mul (AbelKernel.differentiable (Nat.cast_nonneg m) (AbelStairs.measurable _)
    (fun x _ => bounded mp χ non x) hs)

theorem agrees {m : ℕ} (mp : 0<m) (χ : Character m) {s : ℂ} (hs : 1<s.re) :
    continued χ s=LSeries ↗χ s := right _ hs ((χ.LSeriesSummable_iff mp.ne').mpr hs)

theorem logAtRight {m : ℕ} (mp : 0<m) (χ : Character m) {s : ℂ} (hs : 1<s.re) :
    DiscStripSource.negativeLogDer (continued χ) s=MangoldtPerron.logDer χ s := by
  have eq : continued χ =ᶠ[𝓝 s] LSeries ↗χ := by
    have hs' : s ∈ {z : ℂ | 1 < z.re} := hs
    have hn : {z : ℂ | 1 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs'
    filter_upwards [hn] with z hz
    exact agrees mp χ hz
  rw [DiscStripSource.negativeLogDer,MangoldtPerron.logDer,eq.deriv_eq,eq.self_of_nhds,neg_div]

theorem growth {m : ℕ} (mp : 0<m) (χ : Character m) (non : χ≠1) {s : ℂ} (hs : 0<s.re) :
    ‖continued χ s‖≤‖s‖*((m:ℝ)/s.re) := by
  rw [continued,norm_mul]
  exact mul_le_mul_of_nonneg_left (AbelKernel.bound (AbelStairs.measurable _)
    (fun x _ => bounded mp χ non x) hs) (norm_nonneg _)

/-- All zeros of the canonical primitive nonprincipal continuation in Re>0
are nontrivial. This is the character zero-location hypothesis used below. -/
def GRH : Prop := ∀m : ℕ,0<m → ∀χ : Character m,χ≠1 → DirichletCharacter.IsPrimitive χ →
    ∀s : ℂ,0<s.re → continued χ s=0 → s.re=1/2

end CharacterAbel
#print axioms CharacterAbel.period
#print axioms CharacterAbel.regular
#print axioms CharacterAbel.agrees
#print axioms CharacterAbel.growth
