module

public import BitTapePackCodes
public import BitTapePackSurvey

@[expose] public section

/-! The first walk labels every row by its absolute row number, and
computes a common width before doing any global radix operations. -/
namespace BitTape.Packing
open BitXCode (T num)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape frame)
open Walk (Step Rounds glyph cells)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 60000

open BitYPrivate (listTree)
noncomputable section
namespace Survey

def largest : List (List ℕ) → ℕ
  | [] => 0
  | xs::rs => max (wr xs) (largest rs)

theorem largest_le {rs : List (List ℕ)} {d : ℕ} : largest rs ≤ d ↔ ∀ xs∈rs, wr xs≤d := by
  induction rs with
  | nil => simp [largest]
  | cons xs rs ih => simp [largest,ih]

theorem largest_append (rs ps : List (List ℕ)) : largest (rs++ps)=max (largest rs) (largest ps) := by
  induction rs <;> simp_all [largest,max_assoc]

def records (rs : List (List ℕ)) (i : ℕ) := batch (fun r=>numbered r.2 r.1) (rs.zipIdx i)

theorem records_append (rs ps : List (List ℕ)) (i : ℕ) :
    records (rs++ps) i = records rs i ++ records ps (i+rs.length) := by
  induction rs generalizing i with
  | nil => simp [records,batch]
  | cons r rs ih =>
    have eq (t : List (List ℕ)) : records (r::t) i=segment (numbered i r)++records t (i+1) := by
      simp [records,batch,List.zipIdx_cons]
    rw [List.cons_append,eq,ih,eq,List.append_assoc,List.length_cons,
        show i+1+rs.length=i+(rs.length+1) by omega]

def cap (M : ℕ) := 30*M + 30

variable {M i d : ℕ} {p x ctx : T}

theorem hsize (small : width ctx ≤ M) (hi : i.size ≤ M) (hd : d ≤ M) :
    width (state ctx i d) ≤ 9*M+4 := by
  have hi' := Genus.width_num i
  have hd' := Genus.width_num d
  have aux : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [state,TreeIO.pair_width];omega

theorem one {xs : List ℕ} (small : width ctx ≤ M) (hi : (i+1).size ≤ M) (hd : d ≤ M)
    (hx : width x ≤ M) (hxs : wr xs ≤ M) {c : ℕ} (hc : c ≤ M)
    (run : Call p (.pair ctx x) (listTree num xs) c) :
    Step (solver p).code ((solver p).fee (cap M))
      x (state ctx i d) (segment (numbered i xs)) (state ctx (i+1) (next d xs)) := by
  have si : i.size ≤ M := (Nat.size_le_size (Nat.le_succ i)).trans hi
  have sh := hsize small si hd
  have sz := hsize small hi (show next d xs ≤ M from max_le hd hxs)
  have sn : (segment (numbered i xs)).length ≤ cap M := by
    have hi' := Genus.width_num i
    have eq : (segment (numbered i xs)).length=width (numbered i xs)+1 := by
      simp [segment,tape,bits,TreeIO.width]
    rw [eq,numbered,TreeIO.pair_width]
    unfold wr at hxs
    unfold cap;omega
  let a : Job p := ⟨x,ctx,i,d,xs,c,run⟩
  apply (solver p).step a
  · change c + width (state ctx i d) + wr xs ≤ cap M
    unfold cap;omega
  · exact hx.trans (by unfold cap;omega)
  · exact sh.trans (by unfold cap;omega)
  · exact sz.trans (by unfold cap;omega)
  · exact sn

theorem run {A : Type} (sel : A→T) (f : A→List ℕ) (rs : List A)
    (small : width ctx ≤ M) (hi : (i+rs.length).size ≤ M) (hd : d ≤ M)
    (ok : ∀ r∈rs, width (sel r) ≤ M ∧ wr (f r) ≤ M ∧
        ∃ c≤M, Call p (.pair ctx (sel r)) (listTree num (f r)) c) :
    Rounds (solver p).code ((solver p).fee (cap M))
      (batch sel rs) (state ctx i d) (records (rs.map f) i)
      (state ctx (i+rs.length) (max d (largest (rs.map f)))) rs.length := by
  induction rs generalizing i d with
  | nil =>
    simp only [batch,List.flatMap_nil,List.map_nil,List.length_nil,largest,Nat.add_zero,
      Nat.max_zero]
    exact Rounds.stop _
  | cons a rs ih =>
    obtain ⟨hx,hxs,c,hc,r⟩ := ok a List.mem_cons_self
    rw [List.length_cons] at hi
    have si := (Nat.size_le_size (Nat.add_le_add_left (show 1≤rs.length+1 by omega) i)).trans hi
    have h := ih (i:=i+1) (d:=next d (f a)) (by rw [show i+1+rs.length=i+(rs.length+1) by omega];exact hi)
      (max_le hd hxs) (fun b hb=>ok b (List.mem_cons_of_mem a hb))
    have l := Rounds.step (one small si hd hx hxs hc r) h
    rw [show i+1+rs.length=i+(rs.length+1) by omega, next, max_assoc] at l
    simpa only [records,batch,List.zipIdx_cons,List.flatMap_cons,List.map_cons,largest,wr,
      List.length_cons] using l

end Survey
end
end BitTape.Packing
#print axioms BitTape.Packing.Survey.run
