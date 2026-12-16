module

public import LatePrivateCutoffs
public import MainPrivateEpochProbability
import all MainPrivateEpochSuccess

@[expose] public section

/-! Astra 6.2. Six opportunity bounds share one cumulative raw private
array. This proof applies to the exact rounded late caps and every
fixed shared class, with the rich-class restriction only for row supply. -/
noncomputable section
namespace LatePrivateQuota
open Filter Real Finset IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (timeTop)
open MainRoutedSchedule (Tagged)
open MainPrivateScreenReports (cutoff)
open MainPrivateScreenScan (Caps zeroCounts)
open MainPrivateStoppedDriver
open MainPrivateQuotaRun MainPrivateEpochSuccess MainPrivateArrayTails MainPrivateJointSign
open MainPrivateStoppedClassLaw MainPrivatePrefixRate
open MainPrivatePrefixEndpoint MainPrivatePrefixCount MainPrivatePrefixMass
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open LatePrivateCutoffs (raw counter caps)
open LateAuxiliarySchedule (base reserve)
open scoped Topology Classical BigOperators
open private actual_reserve actual_enough from MainPrivateEpochSuccess
open MainPrivateEpochSuccess (fromShared)
set_option maxHeartbeats 9000000
set_option maxRecDepth 25000

def error (k N : ℕ) : ℝ :=
  4*exp (-((base k+3*reserve k/16)*H N))+6*exp (-(5*reserve k/32)*H N)

theorem cutoffPrices {k : ℕ} (indexed : 15≤k) :
    ∀ᶠ N : ℕ in atTop,
      exp ((base k+reserve k/4+1077/1375-reserve k/32)*H N)≤(raw k N:ℝ) ∧
      (raw k N:ℝ)≤exp ((base k+reserve k/4+1077/1375+reserve k/32)*H N) ∧
      ∀i : Fin 6,
        exp ((base k+reserve k/2+(5-(i.val:ℝ))*(1077/6875)-reserve k/32)*H N)≤(counter k N i:ℝ) := by
  have zp := LatePrivateCutoffs.zetaPos k
  have l := LatePrivateCutoffs.raw_limit indexed
  have lo := l.eventually (lt_mem_nhds (by linarith only [zp] :
    base k+reserve k/4+1077/1375-reserve k/32<base k+reserve k/4+1077/1375))
  have hi := l.eventually (gt_mem_nhds (by linarith only [zp] :
    base k+reserve k/4+1077/1375<base k+reserve k/4+1077/1375+reserve k/32))
  have ct : ∀ᶠ N : ℕ in atTop,∀i : Fin 6,
      base k+reserve k/2+(5-(i.val:ℝ))*(1077/6875)-reserve k/32<
      log (counter k N i:ℝ)/H N := by
    apply eventually_all.mpr
    intro i
    exact (LatePrivateCutoffs.counter_limit indexed i).eventually
      (lt_mem_nhds (by linarith only [zp]))
  filter_upwards [lo,hi,ct,timeTop.eventually_gt_atTop 0] with N lo hi ct Hp
  have rp : 0<(raw k N:ℝ) := Nat.cast_pos.mpr (LatePrivateCutoffs.raw_pos _ _)
  refine ⟨?_,(log_le_iff_le_exp rp).mp ((div_lt_iff₀ Hp).mp hi).le,?_⟩
  · exact ((exp_le_exp.mpr ((lt_div_iff₀ Hp).mp lo).le).trans_eq (exp_log rp))
  · intro i
    have p : 0<(counter k N i:ℝ) := Nat.cast_pos.mpr (LatePrivateCutoffs.counter_pos _ _ _)
    exact (exp_le_exp.mpr ((lt_div_iff₀ Hp).mp (ct i)).le).trans_eq (exp_log p)

variable {u v : ℕ} [Fact (2<u)] [Fact (2<v)]

def pRow {b : ℕ} (hK : cap (u*v)≤2^b) (S : Finset (Reduced (u*v))) (I : Classes u v) : ℝ :=
  singleMass hK (fromShared I (covered S))

def mean (k : ℕ) {b : ℕ} (hK : cap (u*v)≤2^b) (S : Finset (Reduced (u*v))) (I : Classes u v) : ℝ :=
  (raw k (u*v):ℝ)*pRow hK S I

def rowPrice (k : ℕ) {b : ℕ} (hK : cap (u*v)≤2^b) (S : Finset (Reduced (u*v)))
    (I : Classes u v) (target : ℕ) : ℝ :=
  mean k hK S I*(1-pRow hK S I)/(mean k hK S I-(target:ℝ))^2

def screenPrice (k : ℕ) {b : ℕ} (hK : cap (u*v)≤2^b) (I : Classes u v) (j : Fin 5) : ℝ :=
  (raw k (u*v):ℝ)*singleMass hK (fromShared I (prefixClass j))/
    (((caps k (u*v) 0).visits j:ℝ)+1)

def launchPrice (k : ℕ) {b : ℕ} (hK : cap (u*v)≤2^b) (I : Classes u v) : ℝ :=
  (raw k (u*v):ℝ)*singleMass hK (fromShared I launchClass)/
    (((caps k (u*v) 0).launches:ℝ)+1)

private theorem nonnegative {b : ℕ} (hK : cap (u*v)≤2^b) (event : Classes u v→Prop) :
    0≤singleMass hK event := by
  unfold singleMass
  exact sum_nonneg (fun c _ => by
    by_cases h : event c
    · simpa only [if_pos h,MainPrivateJointSign.pointWeight] using
        MainPrivateJointSign.pointWeight_nonneg hK c
    · simp only [if_neg h,le_refl])

private theorem cancellation {N k : ℕ} (i : Fin 6) {p : ℝ} (pn : 0≤p)
    (r : (raw k N:ℝ)≤exp ((base k+reserve k/4+1077/1375+reserve k/32)*H N))
    (c : exp ((base k+reserve k/2+(5-(i.val:ℝ))*(1077/6875)-reserve k/32)*H N)≤(counter k N i:ℝ))
    (price : p≤exp ((-(i.val:ℝ)*(1077/6875)+reserve k/32)*H N)) :
    (raw k N:ℝ)*p/((counter k N i:ℝ)+1)≤exp (-(5*reserve k/32)*H N) := by
  calc
    _ ≤ (exp ((base k+reserve k/4+1077/1375+reserve k/32)*H N)*
        exp ((-(i.val:ℝ)*(1077/6875)+reserve k/32)*H N))/
        exp ((base k+reserve k/2+(5-(i.val:ℝ))*(1077/6875)-reserve k/32)*H N) := by
      apply div_le_div₀ (by positivity) (mul_le_mul r price pn (by positivity)) (by positivity)
      exact c.trans (by linarith)
    _ = _ := by
      rw [←exp_add,←exp_sub,←add_mul,←sub_mul]
      congr 1
      ring

theorem scarcity {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N) (b : ℕ) (hK : cap (u*v)≤2^b)
        (I : Classes u v),
      ((∑ j,screenPrice k hK I j)+launchPrice k hK I)≤6*exp (-(5*reserve k/32)*H N) := by
  have zp := LatePrivateCutoffs.zetaPos k
  have rate := uniform_rate (ε:=reserve k/32) (by positivity)
  filter_upwards [rate,cutoffPrices indexed,lower_class_count rh grh,eventual_quota_count,
    eventually_gt_atTop (0:ℕ)] with N rate lim cl count np
  intro odd rough u v hu hv eq b hK I
  subst N
  have capPos : 0<cap (u*v) := Nat.sqrt_pos.mpr (by omega)
  have classLow := cl odd
  have hWin (j : Fin 5) : screenPrice k hK I j≤exp (-(5*reserve k/32)*H (u*v)) := by
    have localBound := (window_mass hK I j (count rough (before j)) classLow capPos).trans (rate rough (before j))
    rw [before_card] at localBound
    exact cancellation j.castSucc (nonnegative hK _) lim.2.1 (lim.2.2 _) localBound
  have hLaunch : launchPrice k hK I≤exp (-(5*reserve k/32)*H (u*v)) := by
    have localBound := (launch_mass hK I (count rough univ) classLow capPos).trans (rate rough univ)
    simp only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at localBound
    exact cancellation (5:Fin 6) (nonnegative hK _) lim.2.1 (lim.2.2 _) localBound
  have w := sum_le_sum (s:=univ) (fun j _=>hWin j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at w
  linarith only [w,hLaunch]

theorem native {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N) (b : ℕ) (hK : cap (u*v)≤2^b)
      (S : Finset (Reduced (u*v))) (pages : ℕ),
      0<pages → (pages:ℝ)≤exp ((base k+reserve k/16)*H N) →
      ¬MainPhysicalPrivateQuota.misses positive hK S (reserve k/32) →
      ∀I : Classes u v,GoodShared S I →
      ((caps k (u*v) pages).rows:ℝ)<mean k hK S I ∧
      rowPrice k hK S I (caps k (u*v) pages).rows+((∑ j,screenPrice k hK I j)+launchPrice k hK I)≤error k N := by
  have zp := LatePrivateCutoffs.zetaPos k
  have h := ((tendsto_exp_atTop.comp (timeTop.const_mul_atTop (by positivity : 0<reserve k/8))).eventually_ge_atTop 32)
  filter_upwards [scarcity indexed rh grh,cutoffPrices indexed,h] with N scarce cutoff space
  intro odd rough u v hu hv eq b hK S pages pagesPos pagesFit norm I good
  subst N
  let C:=caps k (u*v) pages
  let M:=mean k hK S I
  let E:=exp ((base k+3*reserve k/16)*H (u*v))
  have p := (stopped_pitch hK S (reserve k/32) norm).2 I good
  change exp (-((1077/1375+reserve k/32)*H (u*v)))≤pRow hK S I at p
  have lower : E≤M := by
    calc
      _ = exp ((base k+reserve k/4+1077/1375-reserve k/32)*H (u*v))*
            exp (-((1077/1375+reserve k/32)*H (u*v))) := by
          dsimp only [E]
          rw [←exp_add]
          congr 1
          ring
      _ ≤ _ := mul_le_mul cutoff.1 p (by positivity) (Nat.cast_nonneg _)
  have Mpos : 0<M := (exp_pos _).trans_le lower
  have rooms : (C.rows:ℝ)≤M/2 := by
    have y := (KalaiExactCoin.block_bounds (8*pages) (Nat.mul_pos (by decide) pagesPos)).2
    have Cb : (C.rows:ℝ)≤16*pages := by exact_mod_cast (y.le.trans_eq (by ring))
    have e : exp ((reserve k/8)*H (u*v))*exp ((base k+reserve k/16)*H (u*v))=E := by
      dsimp only [E]
      rw [←exp_add]
      congr 1
      ring
    have h := mul_le_mul space pagesFit (Nat.cast_nonneg _) (by positivity : 0≤exp ((reserve k/8)*H (u*v)))
    simp only [Function.comp_apply] at h
    rw [e] at h
    linarith only [Cb,h,lower]
  have row : rowPrice k hK S I C.rows≤4*exp (-((base k+3*reserve k/16)*H (u*v))) := by
    have pn := nonnegative hK (fromShared I (covered S))
    change 0≤pRow hK S I at pn
    have d0 : 0<M/2 := by positivity
    have d : M/2≤M-(C.rows:ℝ) := by linarith only [rooms]
    change M*(1-pRow hK S I)/(M-(C.rows:ℝ))^2≤_
    calc
      _ ≤ M/(M-(C.rows:ℝ))^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [mul_nonneg Mpos.le pn]
      _ ≤ M/(M/2)^2 := by
        apply div_le_div_of_nonneg_left Mpos.le (sq_pos_of_pos d0)
        exact sq_le_sq.mpr (by rwa [abs_of_pos d0,abs_of_pos (d0.trans_le d)])
      _ = 4/M := by field_simp [Mpos.ne'] <;> ring
      _ ≤ 4/E := div_le_div_of_nonneg_left (by norm_num) (exp_pos _) lower
      _ = _ := by dsimp only [E];rw [exp_neg,div_eq_mul_inv]
  exact ⟨rooms.trans_lt (by linarith only [Mpos]),
    add_le_add row (scarce odd rough u v rfl b hK I)⟩

variable {Row : Type*}

/-- The finite array uses the same shared class at every screen and
every later history. No branch is charged as if it had drawn a fresh class. -/
theorem reached {k b : ℕ} (hK : cap (u*v)≤2^b) (S : Finset (Reduced (u*v))) (pages : ℕ)
    (tapes : PublicTapes u v Row) (I : Classes u v)
    (bounds : ∀ (j : Fin 5) p,Tagged (u*v) j p → p≤cutoff (u*v) j)
    (space : ((caps k (u*v) pages).rows:ℝ)<mean k hK S I) :
    let C:=caps k (u*v) pages
    1-(rowPrice k hK S I C.rows+((∑ j,screenPrice k hK I j)+launchPrice k hK I)+
        physicalEventMass hK (fun t : Fin (raw k (u*v))→Classes u v =>
          ¬GoodTape tapes (covered S) (endpointClasses I t) [])) ≤
      physicalEventMass hK (fun t => profitable (recorded (raw k (u*v)) C tapes I (endpointClasses I t)).result) := by
  let C:=caps k (u*v) pages
  let T:=Fin (raw k (u*v))→Classes u v
  let lack (t : T) := count (fromShared I (covered S)) t<C.rows
  let visit (j : Fin 5) (t : T) := C.visits j<count (fromShared I (prefixClass j)) t
  let launched (t : T) := C.launches<count (fromShared I launchClass) t
  let badTape (t : T) := ¬GoodTape tapes (covered S) (endpointClasses I t) []
  let fail (t : T) := (lack t ∨ ((∃ j,visit j t) ∨ launched t)) ∨ badTape t
  have a : physicalEventMass hK lack≤rowPrice k hK S I C.rows := too_few hK _ _ space
  have b (j : Fin 5) : physicalEventMass hK (visit j)≤screenPrice k hK I j := too_many hK _ _
  have c : physicalEventMass hK launched≤launchPrice k hK I := too_many hK _ _
  have total : physicalEventMass hK fail≤rowPrice k hK S I C.rows+
      ((∑ j,screenPrice k hK I j)+launchPrice k hK I)+physicalEventMass hK badTape := by
    apply (mass_or hK (fun t=>lack t ∨ ((∃ j,visit j t) ∨ launched t)) badTape).trans
    apply add_le_add_left
    apply (mass_or hK lack (fun t=>(∃ j,visit j t) ∨ launched t)).trans
    exact add_le_add a ((mass_or hK (fun t=>∃ j,visit j t) launched).trans
      (add_le_add ((mass_exists hK visit).trans (sum_le_sum (fun j _=>b j))) c))
  have go (t : T) (no : ¬fail t) : profitable (recorded (raw k (u*v)) C tapes I (endpointClasses I t)).result := by
    have h:=not_or.mp no
    have u:=not_or.mp h.1
    have z:=not_or.mp u.2
    exact reached_quota C tapes (covered S) bounds I (endpointClasses I t) (not_not.mp h.2)
      (actual_reserve C I t (fun j a=>z.1 ⟨j,a⟩) z.2) (actual_enough C.rows I (covered S) t u.1)
  exact (sub_le_sub_left total 1).trans ((mass_not hK fail).symm.le.trans (mass_mono hK go))

end LatePrivateQuota
set_option linter.hashCommand false in
#print axioms LatePrivateQuota.native
set_option linter.hashCommand false in
#print axioms LatePrivateQuota.reached
