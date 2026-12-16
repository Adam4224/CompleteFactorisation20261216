module

public import BitYLastResume
public import BitYLastExtra

@[expose] public section

/-! Read the public backend result. Only a returned row uses
the absolute-index lookup, sort, and scalar continuation. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (Response RPivots)
open BitYBackend (Rate Cost Final)
open BitPrivateInitializedSlot (raw)
open BitPublicPaidTerminal (numericalRows)

variable {k N : ℕ}

open BitYPre (add_apply mul_apply)
open BitYSetup (get)
open LiteralSelectedRows (absolute)


noncomputable def chosen (z : Final k N) (ids ρ : T) (b : ℕ) (u : T) :=
  push u.left rootBody (node (.pair (.tag 1) u) (count z) (debit z) b (push ids remaining ρ))

def Jobs (z : Final k N) (ρ : T) (limit : ℕ) :=
  ∀ ids, RL (RIndex z.call.archive) z.call.ids ids →
    ∃ j u b, j≤2 ∧ b≤budget z ∧
      Within runPublic (push ids remaining ρ) (.pair (.pair (.tag j) u) (num b)) limit ∧
      (j=1 → ∀ t, RL (RAbs (raw k N)) (absolute z.call.archive z.call.ids) t →
        ∃ v, Within scalar (push t scalar (chosen z ids ρ b u)) v limit)

variable {z : Final k N} {ρ x y t ids u : T} {b limit : ℕ}

theorem resume_ids
    (hx : RRows (raw k N) z.call.archive.privateRows x)
    (hi : RL (RIndex z.call.archive) z.call.ids ids)
    (e : get ρ 4=.pair x (.pair y t)) (k0 : get ρ 8=num (raw k N)) (n0 : get ρ 7=num N.size)
    (h : ∀ v, RL (RAbs (raw k N)) (absolute z.call.archive z.call.ids) v →
        ∃ w, Within scalar (push v scalar (chosen z ids ρ b u)) w limit) :
    ∃ w, Within decision (node (.pair (.tag 1) u) (count z) (debit z) b (push ids remaining ρ))
      w (absPrice z+limit+150+tickFee (debit z) b) := by
  let m := chosen z ids ρ b u
  obtain ⟨v,c,r⟩ := absolute_body hx hi y t m
  obtain ⟨w,q⟩ := h v r
  have d := idx 13 (num (raw k N)) (env:=m) k0
  have f := idx 12 (num N.size) (env:=m) n0
  have ar := idx 9 (.pair x (.pair y t)) (env:=m) e
  have vals := idx 4 ids (env:=m) rfl
  have p : Within rootBody m w (absPrice z+limit+150) :=
    (Within.app .lam (.app (.app (.app (.app .lam d .lam) f .lam) ar .lam) vals c) q).mono
      (by unfold absPrice; omega)
  exact ⟨w,resume (u:=u) (ρ:=push ids remaining ρ) (n:=count z) (a:=debit z) (b:=b) p⟩

theorem post_jobs {s : Stage k N} {w : T} (r : Response N N.size (source s.v) w)
    (reached : ∃ t, source s.v=some (.row (z.call.F,z.call.archive.pivotRows,z.call.payload),t))
    (from_log : let _ := s.v.nz; z.call.archive.privateRows=numericalRows k N s.v.log)
    (jobs : Jobs z (frame s w) limit) : post s w z (limit+limit+extra z+extra z) := by
  let _ := s.v.nz
  obtain ⟨t,eq⟩ := reached
  rw [eq] at r
  obtain ⟨_,rfl,v,w,rfl,h,_⟩ := r
  obtain ⟨f,_,out,_,p,x,rfl,hp,hx⟩ := h.2.1
  let e := lastEnv s.r v s.ρ
  have a : BitYSetup.get e 4=s.x := s.head.log
  have hlog : RRows (raw k N) z.call.archive.privateRows (BitYSetup.get e 4) := by
    rw [a,from_log]
    exact BitYFlagSolve.log_repr s.hx
  let g := input k N e
  have pivot : BitYSetup.get e 1=p := by
    change v.right.left.right.left=p
    rw [out]
    rfl
  have pay : BitYSetup.get e 0=x := by
    change v.right.left.right.right=x
    rw [out]
    rfl
  have ar : get g 4=.pair (get e 4) (.pair p .nil) :=
    congrArg (fun j=>T.pair (get e 4) (.pair j .nil)) pivot
  intro ids hi
  obtain ⟨j,u,b,tag,le,run,rest⟩ := jobs ids hi
  let ρ := push ids remaining g
  let δ := push (.pair (.pair (.tag j) u) (num b)) afterRows ρ
  let γ := push (num (count z)) afterCount δ
  have c := tally (k:=k) (N:=N) (ρ:=δ) hlog hp ar
  have d := initial (ρ:=γ) (n:=count z) hx pay rfl rfl
  have next : ∃ q, Within decision (node (.pair (.tag j) u) (count z) (debit z) b ρ) q
      (absPrice z+limit+150+tickFee (debit z) b+tickFee (debit z) b) := by
    by_cases hj : j=1
    · subst j
      obtain ⟨_,l⟩ := resume_ids (z:=z) (ρ:=g) (b:=b) (u:=u) hlog hi ar rfl rfl (rest rfl)
      exact ⟨_,l.mono (Nat.le_add_right _ _)⟩
    obtain ⟨_,l⟩ := ended j u (count z) (debit z) b ρ (by omega)
    exact ⟨_,l.mono (by omega)⟩
  obtain ⟨q,l⟩ := next
  have width := Nat.size_le_size le
  exact ⟨_,(Within.app .lam run (.app .lam c (.app .lam d l))).mono
    (by unfold extra tickFee; dsimp only; omega)⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.post_jobs
