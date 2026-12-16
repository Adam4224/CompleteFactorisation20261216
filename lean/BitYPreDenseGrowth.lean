module

public import BitYPreDense
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! Intermediate dense list bounds for divisions and the two fixed-fuel
Bézout calls. No coefficient value is used as a list length. -/
namespace BitYPre

open BitCantorDenseCoefficients
open BitCantorDenseDegree (trim degree leading)
open BitCantorDenseDivision (divMod)
open BitCantorDenseEuclid (normalize euclid exactDivide BezoutDense)
open GuardedCantorArithmetic (Result)
open BitCantorDenseDivision (divide)

section Ring
variable {R : Type*} [CommRing R] [DecidableEq R]

theorem trim_length (p : Dense R) : (trim p).length≤p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases reduced : trim p with
    | nil =>
      rw [trim,reduced]
      by_cases z : a=0
      · rw [ite_eq_left z]
        exact Nat.zero_le _
      · rw [ite_eq_right z]
        simp
    | cons b q =>
      rw [reduced] at ih
      rw [trim,reduced]
      exact Nat.succ_le_succ ih

theorem leading_index {p : Dense R} {i : ℕ} {a : R} (h : leading p=some (i,a)) : i<p.length := by
  induction p generalizing i a with
  | nil => cases h
  | cons b p ih =>
    simp only [leading] at h
    cases lead : leading p with
    | none =>
      rw [lead] at h
      by_cases z : b=0
      · rw [ite_eq_left z] at h
        cases h
      · rw [ite_eq_right z] at h
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        rw [← h.1]
        exact Nat.succ_pos p.length
    | some v =>
      rcases v with ⟨j,x⟩
      have smaller := ih lead
      rw [lead] at h
      cases h
      exact Nat.succ_lt_succ smaller

theorem degree_length (p : Dense R) : degree p≤p.length := by
  unfold degree
  cases lead : leading p with
  | none => exact Nat.zero_le _
  | some v =>
    obtain ⟨i,a⟩ := v
    exact (leading_index lead).le

theorem monomial_length (d : ℕ) (a : R) : (monomial d a).length=d+1 := by
  simp [monomial]

theorem neg_length (a : Dense R) : (neg a).length=a.length := by simp [neg]
theorem sub_length (a b : Dense R) : (sub a b).length=max a.length b.length := by
  rw [sub,dense_add_length,neg_length]

theorem scale_length (a : R) (p : Dense R) : (scale a p).length=p.length := by simp [scale]

theorem divide_length_budget {p q : Dense R} {M : ℕ} (pos : 0<M)
    (hp : p.length≤M) (hq : q.length≤M) (fuel : ℕ) :
    (divide q fuel p).1.length ≤ 3^fuel*M ∧ (divide q fuel p).2.length ≤ 3^fuel*M := by
  induction fuel generalizing p M with
  | zero => exact ⟨by simp [divide],by simpa only [divide,pow_zero,one_mul] using hp⟩
  | succ n ih =>
    rw [divide]
    split
    · let z := monomial (degree p-degree q) (BitCantorDenseDegree.lc p)
      have smallZ : z.length ≤ M+1 := by rw [monomial_length]; have := degree_length p; omega
      have raw := dense_mul_length q z
      have next : (trim (sub p (mul q z))).length ≤ 3*M := by
        apply (trim_length _).trans
        rw [sub_length]
        exact max_le (by omega) (by omega)
      have qSize : q.length ≤ 3*M := by omega
      obtain ⟨first,last⟩ := ih (by omega : 0<3*M) next qSize
      have le : 3*M ≤ 3^n*(3*M) := by
        simpa only [one_mul] using Nat.mul_le_mul_right (3*M) (Nat.one_le_pow _ _ (by decide))
      have eq : 3^n*(3*M)=3^(n+1)*M := by rw [pow_succ,Nat.mul_assoc]
      change (add z (divide q n (trim (sub p (mul q z)))).1).length ≤ _ ∧ _ ≤ _
      rw [← eq,dense_add_length]
      exact ⟨max_le ((show z.length≤3*M by omega).trans le) first,last⟩
    · change 0 ≤ _ ∧ p.length ≤ _
      have le := Nat.mul_le_mul_right M (Nat.one_le_pow (n+1) 3 (by decide))
      exact ⟨Nat.zero_le _, hp.trans (by simpa only [one_mul] using le)⟩

def divisionWidth (w : ℕ) : ℕ := 3^(w+1)*(w+1)

theorem division_width {p q : Dense R} {w : ℕ} (hp : p.length≤w) (hq : q.length≤w) :
    (divMod p q).1.length≤divisionWidth w ∧ (divMod p q).2.length≤divisionWidth w := by
  unfold divMod
  split
  · have l := (degree_length p).trans hp
    have h := divide_length_budget (show 0<w+1 by omega) (hp.trans (by omega)) (hq.trans (by omega)) (degree p+1)
    have le : 3^(degree p+1)*(w+1) ≤ divisionWidth w := by unfold divisionWidth; gcongr
    exact ⟨h.1.trans le,h.2.trans le⟩
  · exact ⟨Nat.zero_le _,hp.trans (by unfold divisionWidth; nlinarith [Nat.one_le_pow (w+1) 3 (by decide)])⟩

end Ring

theorem normalize_width {n : ℕ} {p : Dense (ZMod n)} {q : Dense (ZMod n) × ZMod n}
    (h : normalize p = .ok q) : q.1.length ≤ p.length := by
  unfold BitCantorDenseEuclid.normalize at h
  dsimp only at h
  split at h
  · rw [← Result.ok.inj h]
    exact Nat.zero_le _
  · rw [← Result.ok.inj h]
    exact (trim_length _).trans_eq (scale_length _ _)
  · cases h

theorem exact_divide_width {n w : ℕ} {a b q : Dense (ZMod n)} (wa : a.length≤w) (wb : b.length≤w)
    (h : exactDivide a b = .ok q) : q.length ≤ divisionWidth w := by
  unfold BitCantorDenseEuclid.exactDivide at h
  dsimp only at h
  split at h
  · rw [← Result.ok.inj h]
    exact (division_width wa wb).1
  · cases h
  · cases h

def bezoutWidth : ℕ → ℕ → ℕ
  | 0,w => w+1
  | fuel+1,w => 2*bezoutWidth fuel (divisionWidth w)+divisionWidth w+w+1

theorem euclid_width {n w : ℕ} {a b : Dense (ZMod n)} (wa : a.length≤w) (wb : b.length≤w)
    (fuel : ℕ) {q : BezoutDense n} (h : euclid fuel a b = .ok q) :
    q.d.length≤bezoutWidth fuel w ∧ q.s.length≤bezoutWidth fuel w ∧ q.t.length≤bezoutWidth fuel w := by
  induction fuel generalizing w a b q with
  | zero => cases h
  | succ fuel ih =>
    unfold BitCantorDenseEuclid.euclid at h
    obtain ⟨z,zok,next⟩ := bind_ok h
    have wsz := (normalize_width zok).trans wb
    dsimp only at next
    split at next
    · obtain ⟨v,vok,last⟩ := bind_ok next
      have wv := (normalize_width vok).trans wa
      rw [← Result.ok.inj last]
      simp only [List.length_singleton,List.length_nil,bezoutWidth]
      exact ⟨by omega,by omega,by omega⟩
    · let qr := divMod a z.1
      have qrW := division_width wa wsz
      have grows : w≤divisionWidth w := by unfold divisionWidth; nlinarith [Nat.one_le_pow (w+1) 3 (by decide)]
      obtain ⟨v,vok,last⟩ := bind_ok next
      obtain ⟨d,s,t⟩ := ih (wsz.trans grows) qrW.2 vok
      rw [← Result.ok.inj last]
      simp only [scale_length,sub_length,bezoutWidth]
      have product := dense_mul_length v.t (divMod a z.1).1
      exact ⟨by omega,by omega,max_le (by omega) (by omega)⟩

end BitYPre
