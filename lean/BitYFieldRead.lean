module

public import BitYFieldSize

@[expose] public section

noncomputable section
namespace BitYField
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open BitYFlag (RData RTape)
open BitYFlagPhysical (enough)
open BitYBaseCalls (Coefficients)
open BitYSetup.Field (baseForm formBits)
open BitYPre (indexed)
open BitYBackend (Rate Cost)
open Filter
set_option maxHeartbeats 2800000
set_option maxRecDepth 26000
variable {k N n m Q r B : ℕ} {ρ x y z u v t a b g : T}

variable (d : InitGeometry k N)
noncomputable def Data (d : InitGeometry k N) (x : T) :=
  let _ := d.nz
  RData k N d.n d.m d.data x

noncomputable def getTape (n : ℕ) := T.arg.lam.app (T.arg.snd.snd.snd.snd.snd.snd.fst.lam.app (index n))
noncomputable def selectQ := T.arg.fst.lam.app (T.arg.fst.lam.app (getTape 6))
noncomputable def selectR := T.arg.snd.lam.app (T.arg.fst.lam.app (getTape 7))
noncomputable def selectXs := T.arg.snd.fst.lam.app (getTape 9)

theorem read_tape (n : ℕ) (h : Within (index n) ρ x B) :
    Within (getTape n) ρ (tail x) (B+15) :=
  (Within.app .lam (.app .lam h Within.arg.snd.snd.snd.snd.snd.snd.fst) Within.arg).mono (by omega)

theorem pair (h : Data d x) : (tail x).left = .pair (num (prime d)) (num (offset d)) := by
  let _ := d.nz
  have r : RTape d.data.z.val (tail x) := h.2.2.2.2.2.2.1
  obtain ⟨_,_,eq,rfl,rfl⟩ := r.1
  exact eq

theorem read_prime (h : Data d x) (at₀ : Within (index 6) ρ x 14) :
    Within selectQ ρ (num (prime d)) 44 := by
  have t := Within.app .lam (read_tape _ at₀) Within.arg.fst
  rw [pair d h] at t
  exact (Within.app .lam t Within.arg.fst).mono (by decide)

theorem read_offset (h : Data d x) (at₀ : Within (index 7) ρ x 16) :
    Within selectR ρ (num (offset d)) 44 := by
  have t := Within.app .lam (read_tape _ at₀) Within.arg.fst
  rw [pair d h] at t
  exact (Within.app .lam t Within.arg.snd).mono (by decide)

theorem read_list (at₀ : Within (index 9) ρ x 20) :
    Within selectXs ρ (tail x).right.left 44 :=
  (Within.app .lam (read_tape _ at₀) Within.arg.snd.fst).mono (by decide)

theorem read_form (h : Data d x) (main : Coefficients N d.n x.left) (bound : Bounds d)
    (hn : Within (index 11) ρ (num d.n) 24)
    (q : Within (index 1) ρ (num (prime d)) 4)
    (off : Within (index 0) ρ (num (offset d)) 2)
    (data : Within (index 8) ρ x 18) :
    ∃ v, Within fixedCode ρ v (budget d+150) ∧
      BitYSource.Field N (prime d) (offset d) (form d) (xs d) (bad d) v (tail x).right.left (budget d) := by
  let _ := d.nz
  obtain ⟨v,hv,c⟩ := built main hn q off data
  have le := bound.head
  unfold BitYFlag.headCost at le
  rw [eq_base d h main]
  have r : RTape d.data.z.val (tail x) := h.2.2.2.2.2.2.1
  refine ⟨v,hv.mono (by omega),bound.degree,bound.q,bound.r,?_,?_,bound.len,bound.coord,r.2.1,bound.badSize⟩
  · exact fun i => (BitYSetup.Field.base_bound ..).trans (by omega)
  · exact fun i => (c i).mono (by omega)
end BitYField
#print axioms BitYField.read_form
