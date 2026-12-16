module

public import MainPrivateGenusLimit

@[expose] public section

namespace BitInput
def admissible (N : ℕ) := N.Coprime 6 ∧ Odd N ∧ MainPrivateGenusLimit.Rough N ∧ ¬∃b e : ℕ,1<b ∧ 1<e ∧ b^e=N
end BitInput
