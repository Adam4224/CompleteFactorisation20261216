module

public import BitTapeSweep

@[expose] public section

/-! Read one physical field descriptor. Each group is stored backwards
so a single sweep places each digit directly on its final register. -/
namespace BitTape.PreHit.Main.Loader
abbrev L := List Cell
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 60000
variable {k N : ℕ}

inductive Reg where
  | src | key | rows | modulus | arg | low | lead | points
  deriving DecidableEq
instance : Fintype Reg := ⟨{.src,.key,.rows,.modulus,.arg,.low,.lead,.points},
  by intro i;cases i <;> simp⟩

def bank {α : Type} (s j r n m p a x : α) : Reg → α
  | .src => s
  | .key => j
  | .rows => r
  | .modulus => n
  | .arg => m
  | .low => p
  | .lead => a
  | .points => x

def command (i : Reg) (c : Cell) : Reg → Cmd Cell :=
  fun t=>if t=.src then .pop else if t=i then .push c else .stay

def rule (i : Reg) : Rule Reg Cell Bool
  | true,_ => (true,fun _=>.stay)
  | false,h =>
    match h .src with
    | none => (true,fun _=>.stay)
    | some c => if c=.sep then (true,fun t=>if t=.src then .pop else .stay)
      else (false,command i c)

def read (i : Reg) := (Sweep.identity Reg).call (rule i) false true (fun _=>rfl)

def pair (i : Reg) (v : Store Reg Cell) (s o : L) : Store Reg Cell :=
  fun t=>if t=.src then s else if t=i then o else v t

theorem chunk (i : Reg) (ne : i≠.src) (v : Store Reg Cell) (xs s o : L)
    (clean : Cell.sep ∉ xs) :
    BitTape.Runs (rule i) false (pair i v (xs++(.sep::s)) o) true
      (pair i v s (xs.reverse++o)) (xs.length+1) := by
  induction xs generalizing o with
  | nil =>
    apply BitTape.Runs.one rfl
    intro t
    by_cases h : t=.src
    · subst t;rfl
    simp [rule,peek,pair,h,Cmd.act]
  | cons c xs ih =>
    have hd : c≠.sep := by intro e;apply clean;rw [e];simp
    have h : BitTape.Runs (rule i) false (pair i v ((c::xs)++(.sep::s)) o) false
        (pair i v (xs++(.sep::s)) (c::o)) 1 := by
      apply BitTape.Runs.one
      · simp [rule,peek,pair,hd]
      · intro t
        by_cases ht : t=.src
        · subst t;simp [rule,peek,pair,command,hd,Cmd.act]
        by_cases eq : t=i
        · subst t;simp [rule,peek,pair,command,hd,ne,Cmd.act]
        simp [rule,peek,pair,command,hd,ht,eq,Cmd.act]
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih _ (fun hx=>clean (List.mem_cons_of_mem _ hx)))).mono (by omega)

theorem pop (i : Reg) (ne : i≠.src) (v u : Store Reg Cell) (xs s : L)
    (clean : Cell.sep ∉ xs) (src : v .src=xs.reverse++(.sep::s))
    (dst : v i=[]) (rest : u .src=s) (out : u i=xs)
    (same : ∀ t,t≠.src→t≠i→v t=u t) : (read i).Exec v u (xs.length+1) := by
  have a := chunk i ne v xs.reverse s [] (by simp [clean])
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at a
  apply (Sweep.identity Reg).invoke (fun _=>rfl) a
  · intro t
    change pair i v (xs.reverse++(.sep::s)) [] t = v t
    unfold pair;split_ifs <;> subst_vars <;> simp_all only
  · intro t
    change pair i v s xs t = u t
    unfold pair;split_ifs <;> subst_vars <;> first | rfl | apply same <;> assumption
  · intro t e;cases e


end BitTape.PreHit.Main.Loader
