import ConLecheX86.F2.Prove.F9.RetopLink

open Kraken.X64

namespace ConLecheX86.F2.Prove.Cap16.StepFront

open ConLeche ConLecheX86.Model

/-- **The front's environment table is empty**: from `frontHF2`'s `.ok` arm, which builds the state with
`env := EnvT.empty`. -/
theorem frontH_env_empty {C : CoreI} {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    {b pb : ByteArray} {σ : DS C} {ds : List DeclH}
    (h : frontHF2 C rd room cap preB prep init b pb = .ok (σ, ds)) : σ.env = EnvT.empty := by
  unfold frontHF2 at h
  split at h
  · exact nomatch h
  next o st1 hb =>
  split at h
  · exact nomatch h
  next st2 pre hp1 =>
  split at h
  · exact nomatch h
  next st3 ds3 hp2 =>
  split at h
  · exact nomatch h
  next ds' hpr =>
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  rfl

/-- **The front's core state is an entry state**: `init` at the input's size and the front's store. -/
theorem frontH_core {C : CoreI} {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    {b pb : ByteArray} {σ : DS C} {ds : List DeclH}
    (h : frontHF2 C rd room cap preB prep init b pb = .ok (σ, ds)) : ∃ n st, σ.core = init n st := by
  unfold frontHF2 at h
  split at h
  · exact nomatch h
  next o st1 hb =>
  split at h
  · exact nomatch h
  next st2 pre hp1 =>
  split at h
  · exact nomatch h
  next st3 ds3 hp2 =>
  split at h
  · exact nomatch h
  next ds' hpr =>
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  exact ⟨_, _, rfl⟩

/-- **No constant at the front**: the form a `TiledW` field over `σ.env.consts` is discharged with. -/
theorem frontH_no_const {C : CoreI} {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {prep : Store → Array DeclH → Array DeclH → Except Exit (Array DeclH)} {init : Nat → Store → C.CS}
    {b pb : ByteArray} {σ : DS C} {ds : List DeclH}
    (h : frontHF2 C rd room cap preB prep init b pb = .ok (σ, ds)) {k : Nat} {c : CInfoH} :
    σ.env.consts[k]? ≠ some c := by
  rw [frontH_env_empty h]
  simp [EnvT.empty]

end ConLecheX86.F2.Prove.Cap16.StepFront
