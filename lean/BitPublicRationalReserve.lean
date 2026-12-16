module

public import BitPublicRationalPrice

@[expose] public section

/-! Astra 6.2. The exact grouped rational stream has a budget computed
from the unsorted encountered keys and integer exponents. -/
namespace BitPublicRationalReserve

open LiteralPublicRational (Entry sorted grouped combine code)
open FifthSignedSourceWord (RationalKey)
open BitPublicBackendClock (keyWidths rationalRun combineRun combine_value)
open BitPublicRationalPrice (entryPrice fold_bound)
open BitPublicOrderClock (addTicks width)
open MainInternalChildLoop (Outcome)

set_option maxHeartbeats 10500000
set_option maxRecDepth 26000

def exponentMass (xs : List Entry) : ℕ := (xs.map (fun p=>p.2.natAbs)).sum

@[simp] theorem exponent_cons (x : Entry) (xs : List Entry) :
    exponentMass (x::xs)=x.2.natAbs+exponentMass xs := by
  simp only [exponentMass,List.map_cons,List.sum_cons]

theorem exponent_member (xs : List Entry) (x : Entry) (h : x∈xs) : x.2.natAbs≤exponentMass xs := by
  induction xs with
  | nil => exact (List.not_mem_nil h).elim
  | cons p ps ih =>
    rw [exponent_cons]
    rcases List.mem_cons.mp h with rfl|mem
    · exact Nat.le_add_right _ _
    · exact (ih mem).trans (Nat.le_add_left _ _)

theorem combine_mass (xs : List Entry) : exponentMass (combine xs)≤exponentMass xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases previous : combine ps with
    | nil =>
      simp only [combine,previous,exponentMass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        add_zero]
      exact Nat.le_add_right _ _
    | cons q qs =>
      rw [previous] at ih
      by_cases same : code p.1=code q.1
      · simp only [combine,previous,if_pos same]
        have triangle := Int.natAbs_add_le p.2 q.2
        simp only [exponent_cons,Prod.snd] at ih ⊢
        omega
      · simp only [combine,previous,if_neg same]
        rw [exponent_cons,exponent_cons p ps]
        exact Nat.add_le_add_left ih _

theorem combine_length (xs : List Entry) : (combine xs).length≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases previous : combine ps with
    | nil =>
      simp only [combine,previous,List.length_cons,List.length_nil]
      exact Nat.succ_le_succ (Nat.zero_le _)
    | cons q qs =>
      rw [previous] at ih
      by_cases same : code p.1=code q.1
      · simp only [combine,previous,if_pos same,List.length_cons] at ih ⊢
        omega
      · simp only [combine,previous,if_neg same,List.length_cons] at ih ⊢
        omega

theorem keyWidths_fit (xs : List Entry) (e : Entry) (h : e∈xs) : (code e.1).size≤keyWidths xs := by
  have inc (n : ℕ) (xs : List Entry) :
      n≤xs.foldl (fun w p=>max w (code p.1).size) n := by
    induction xs generalizing n with
    | nil => exact Nat.le_refl _
    | cons p ps ih => exact (le_max_left _ _).trans (ih _)
  have contains (n : ℕ) (xs : List Entry) (h : e∈xs) :
      (code e.1).size≤xs.foldl (fun w p=>max w (code p.1).size) n := by
    induction xs generalizing n with
    | nil => exact (List.not_mem_nil h).elim
    | cons p ps ih =>
      rcases List.mem_cons.mp h with rfl|mem
      · exact (le_max_right _ _).trans (inc _ _)
      · exact ih _ mem
  exact contains 1 xs h

theorem sorted_mass (xs : List Entry) : exponentMass (sorted xs)=exponentMass xs :=
  ((LiteralPublicRational.sorted_perm xs).map _).sum_eq

def mergePrice (A K W : ℕ) : ℕ :=
  (A+1)+64*(A+1)*(2*K+1)^2+16*(A+1)*(2*W+3)

theorem combine_price (A K M : ℕ) (xs : List Entry)
    (keys : ∀x∈xs,(code x.1).size≤K) (mass : exponentMass xs≤M) :
    (combineRun A xs).2≤(A+1)+xs.length*mergePrice A K M.size := by
  induction xs with
  | nil => simp only [combineRun,List.length_nil,zero_mul,add_zero,le_refl]
  | cons p ps ih =>
    have massTail : exponentMass ps≤M :=
      (Nat.le_add_left (exponentMass ps) p.2.natAbs).trans (by simpa only [exponent_cons] using mass)
    have child := ih (fun x hx =>keys x (List.mem_cons_of_mem _ hx)) massTail
    let T := mergePrice A K M.size
    have unit : A+1≤T := by
      change A+1≤(A+1)+64*(A+1)*(2*K+1)^2+16*(A+1)*(2*M.size+3)
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    cases prev : combine ps with
    | nil =>
      simp only [combineRun,combine_value,prev,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      exact (Nat.add_le_add child unit).trans_eq (by ring)
    | cons q qs =>
      have pKey := keys p (List.mem_cons_self)
      have qKey : (code q.1).size≤K := by
        have mem : q∈combine ps := by rw [prev]; exact List.mem_cons_self
        obtain ⟨e,he,same⟩ := List.mem_map.mp (LiteralPublicRational.keys mem)
        rw [←same]
        exact keys e (List.mem_cons_of_mem _ he)
      have pWidth : p.2.natAbs.size≤M.size :=
        Nat.size_le_size ((exponent_member (p::ps) p (List.mem_cons_self)).trans mass)
      have qWidth : q.2.natAbs.size≤M.size := by
        have expect := combine_mass ps
        rw [prev] at expect
        exact Nat.size_le_size ((exponent_member (q::qs) q (List.mem_cons_self)).trans (expect.trans massTail))
      have kCap : 64*(A+1)*((code p.1).size+(code q.1).size+1)^2≤64*(A+1)*(2*K+1)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have eCap : addTicks A p.2 q.2≤16*(A+1)*(2*M.size+3) := by
        unfold addTicks width
        exact Nat.mul_le_mul_left _ (by omega)
      by_cases hit : code p.1=code q.1
      · simp only [combineRun,combine_value,prev,if_pos hit,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
        exact (Nat.add_le_add (Nat.add_le_add child kCap) eCap).trans
          ((Nat.le_add_right _ (A+1)).trans_eq (by unfold mergePrice; ring))
      · simp only [combineRun,combine_value,prev,if_neg hit,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
        exact (Nat.add_le_add child kCap).trans
          ((Nat.le_add_right _ (16*(A+1)*(2*M.size+3)+(A+1))).trans_eq (by unfold mergePrice; ring))

def ceiling (A N : ℕ) (xs : List Entry) : ℕ :=
  let count := xs.length
  let K := keyWidths xs
  let M := exponentMass xs
  ((A+1)+count*entryPrice A N M.size)+((A+1)+count*mergePrice A K M.size)+
    512*(A+1)*(count+1)*(count.size+1)*(K+1)^2

theorem rational_ceiling {N : ℕ} [NeZero N] (A : ℕ) (r : RationalKey→ZMod N) (xs : List Entry) :
    (rationalRun A r xs).2≤ceiling A N xs := by
  let Y := sorted xs
  let K := keyWidths xs
  let M := exponentMass xs
  have sizeY : Y.length=xs.length := (LiteralPublicRational.sorted_perm xs).length_eq
  have keys (e : Entry) (h : e∈Y) : (code e.1).size≤K :=
    keyWidths_fit xs e ((LiteralPublicRational.sorted_perm xs).mem_iff.mp h)
  have exponents : exponentMass Y≤M := (sorted_mass xs).le
  have join := combine_price A K M Y keys exponents
  rw [sizeY] at join
  have widths (x : Entry) (h : x∈combine Y) : x.2.natAbs.size≤M.size :=
    Nat.size_le_size ((exponent_member (combine Y) x h).trans ((combine_mass Y).trans exponents))
  have fold := fold_bound A r (combine Y) 1 M.size widths
  have rows := (combine_length Y).trans_eq sizeY
  have tail := fold.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (entryPrice A N M.size) rows) _)
  simp only [rationalRun,combine_value,ceiling]
  exact Nat.add_le_add_right (Nat.add_le_add tail join) _

end BitPublicRationalReserve

set_option linter.hashCommand false in
#print axioms BitPublicRationalReserve.rational_ceiling
