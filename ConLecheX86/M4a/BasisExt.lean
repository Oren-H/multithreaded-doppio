module

public import ConLecheX86.M4a.Real
public import ConLecheX86.M4a.PinnedLink
public import ConLecheX86.M2.Meta

@[expose] public section

namespace ConLecheX86.Link.BasisExt

open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms

/-- The declaration level's state of the checker (M4a's `DS` over the knot's core). -/
abbrev StM : Type := DS (knotCore m3Bodies)

/-- A node of the store stays a node as the store grows. -/
theorem node_isSome_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle}
    (hl : (st.node? h).isSome) : (st'.node? h).isSome := by
  simp only [Store.node?] at hl ⊢
  cases he : st.nodes[h]? with
  | none => rw [he] at hl; simp at hl
  | some ent => rw [hx.nodes h ent he]; rfl

/-- An expression that decodes keeps its decode as the store grows. -/
theorem decodeE_isSome_ext {st st' : Store} (hx : Store.Ext st st') {h : Handle}
    (hd : (st.decodeE h).isSome) : (st'.decodeE h).isSome := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
  rw [decodeE_ext hx he]; rfl

/-- A record that decodes keeps its decode as the store grows. -/
theorem decD_isSome_ext {st st' : Store} (hx : Store.Ext st st') {r : DeclH}
    (hd : (st.decD r).isSome) : (st'.decD r).isSome := by
  obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hd
  rw [Kept.decD_ext hx hd']; rfl

theorem basisNamesOkH_ext {st st' : Store} (hx : Store.Ext st st') {r : DeclH}
    (hd : (st.decD r).isSome) : basisNamesOkH st' r = basisNamesOkH st r := by
  obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hd
  rw [basisNamesOkH_eq hd', basisNamesOkH_eq (Kept.decD_ext hx hd')]

theorem basisOkM3R_stable {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    {σ σ' : StM} {r : DeclH} (hx : σ.core.store.Ext σ'.core.store) (hd : (σ.core.store.decD r).isSome)
    (h : (theCheckerM3R rd room cap preB).basisOk σ' r = some true) :
    (theCheckerM3R rd room cap preB).basisOk σ r = some true := by
  have e : basisNamesOkH σ'.core.store r = basisNamesOkH σ.core.store r := basisNamesOkH_ext hx hd
  change basisNamesOkH σ'.core.store r = some true at h
  change basisNamesOkH σ.core.store r = some true
  rw [← e]; exact h

/-- **Every record the front returns decodes in the front's state** (M4a's `frontH_ok`, its `RecOk`). -/
theorem theCheckerM3R_front_decD {rd : Parse.LineReader} (hrd : Parse.ReaderSound rd) {room : Parse.Room}
    {cap : Nat} {preB : ByteArray} (hcap1 : 1 ≤ cap) (hcap2 : cap ≤ 2 ^ 32) {b pb : ByteArray} {σ0 : StM}
    {rs : List DeclH} (h : (theCheckerM3R rd room cap preB).front b pb = .ok (σ0, rs)) :
    ∀ r ∈ rs, (σ0.core.store.decD r).isSome :=
  (frontH_ok (C := knotCore m3Bodies) (KOK := KOKB (RState.init (Store.empty 0) 0).strict) (theCold (knotCore m3Bodies) (thePinArms (knotCore m3Bodies)))
    (indArmH (knotCore m3Bodies) (theCold (knotCore m3Bodies) (thePinArms (knotCore m3Bodies))))
    hcap1 hcap2 hrd (fun hwf hp => Parse.parseStream_grows hwf hp)
    (fun hwf hp hpre hds => Prep.prepH_link hwf hpre hds hp) (fun _ _ => rfl) (knotInit_okL m3Bodies) h).2.2.1

end ConLecheX86.Link.BasisExt
