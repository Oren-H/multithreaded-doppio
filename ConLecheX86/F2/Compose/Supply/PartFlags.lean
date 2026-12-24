import ConLecheX86.Compose.Supply.PartFlags
import ConLecheX86.F2.Prove.F10.FrMainPure
import ConLecheX86.F2.Prove.F10.BiInit.Defs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Model.Builtin ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Compose.Supply.PartFlags

/-- **`BiFlags` at the front's entry**. For a call whose ghost table is the pinned one (`hbs`, `hws`, `hH`,
`hfl`) and whose entry store is well formed, one `biInitTF2` run gives both conjuncts: the flag answer from
`biInitT_specF2`'s last conjunct and the liveness from `live_of_flagOf`. -/
theorem biFlags_of_biInitT {T : ConLecheX86.F2.Prove.F10.BiInit.BiTabs}
    (x : ConLecheX86.F2.Prove.F10.BiInit.Args T) {o : BiOut} {st' : Store}
    (hctx : x.st.ctx = []) (hwf : x.st.WF) (hbs : x.bs = biStrs) (hws : x.ws.map BitVec.toNat = biSteps)
    (hH : x.H0 = emptyH) (hfl : x.fl0 = [])
    (ho : biInitTF2 x.st = some (o, st')) : ConLecheX86.F2.Prove.F10.FrMain.BiFlags x := by
  have hspec := ConLecheX86.Link.biInitT_specF2 hctx hwf ho
  intro rN hrun
  have hrun' : runStepsF2 biStrs biSteps ⟨x.st, emptyH, []⟩ = some rN := by
    rw [← hbs, ← hws, ← hH, ← hfl] at *
    exact hrun
  have hst : rN.st = st' ∧ rN.flags = o.flags := by
    unfold biInitTF2 at ho
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at ho
    obtain ⟨r, hr, wk, _, ho1, ho2⟩ := ho
    rw [hrun'] at hr
    cases hr
    exact ⟨ho2, by rw [← ho1]⟩
  obtain ⟨hst1, hst2⟩ := hst
  refine ⟨fun h n hd => ?_, fun n hn => ?_⟩
  · have := hspec.2.2.2 (hn := h) (n := n) (by rw [← hst1] at *; exact hd)
    rw [hst2, this.1, this.2]
  · obtain ⟨hh, hdec⟩ := ConLecheX86.Compose.Supply.PartFlags.live_of_flagOf hspec.2.2.1 hn
    exact ⟨hh, by rw [hst1]; exact hdec⟩

/-- The empty store holds no node. -/
theorem node?_empty {cap : Nat} {h : Handle} : (Store.empty2 cap).node? h = none := by
  simp [Store.node?, Store.empty2]

/-- The empty store decodes no name. -/
theorem decodeN_empty {cap : Nat} {h : Handle} : (Store.empty2 cap).decodeN h = none := by
  unfold Store.decodeN
  simp [Store.viewN?, node?_empty]

/-- The empty store has no declaration installed: `BiInit.ArgsOK`'s ninth conjunct at the entry. -/
theorem declOf_empty {cap : Nat} {h : Handle} : (Store.empty2 cap).declOf h = 0 := by
  simp [Store.declOf, Store.empty2]

theorem nameW2_empty {cap : Nat} {us : List (BitVec 32)} {fl : Handle → Nat} :
    ConLecheX86.F2.Prove.F10.BiInit.NameW2 (Store.empty2 cap) us fl := by
  intro h hd
  rw [decodeN_empty] at hd
  exact absurd hd (by simp)

theorem elW2_empty {cap : Nat} {us : List (BitVec 32)} :
    ConLecheX86.F2.Prove.F10.BiInit.ElW2 (Store.empty2 cap) us := by
  intro h hn _
  rcases hn with ⟨e, he⟩ | ⟨l, hl⟩ <;> rw [node?_empty] at * <;> exact absurd (by assumption) (by simp)

theorem constW3_empty {cap : Nat} {us : List (BitVec 32)} :
    ConLecheX86.F2.Prove.F10.BiInit.ConstW3 (Store.empty2 cap) us := by
  intro h hn
  obtain ⟨n, us, hc⟩ := hn
  rw [node?_empty] at hc
  exact absurd hc (by simp)

theorem argsOK_of_entry {T : ConLecheX86.F2.Prove.F10.BiInit.BiTabs}
    (x : ConLecheX86.F2.Prove.F10.BiInit.Args T) {cap : Nat}
    (hst : x.st = Store.empty2 cap) (hH : x.H0 = emptyH) (hfl : x.fl0 = [])
    (hg0 : x.g0 = ⟨ConLecheX86.Link.emptyG, []⟩)
    (hbs : x.bs = biStrs) (hws : x.ws.map BitVec.toNat = biSteps)
    (himg : StoreImgOK2 x.st x.img) (hflo : x.img.fl = 0) (hvok : T.V.ok x.st x.img x.vi)
    (hhrel : ConLecheX86.Prove.F10.BiInit.HRel x.H0 x.hs)
    (hwsl : x.ws.length < 2 ^ 60) (hbsl : x.bs.length < 2 ^ 60) :
    ConLecheX86.F2.Prove.F10.BiInit.ArgsOK x := by
  refine ⟨himg, hvok, hhrel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwsl, hbsl, ?_, by rw [hst]; rfl, hflo⟩
  · rw [hH, hg0]; exact ConLecheX86.Link.rel_empty x.st
  · rw [hfl, hg0]; simp [ConLecheX86.Link.FRel]
  · rw [hst]; exact nameW2_empty
  · rw [hst]; exact elW2_empty
  · rw [hst]; exact constW3_empty
  · intro h; rw [hst]; exact declOf_empty
  · rw [hfl]; simp
  · show (ConLecheX86.Link.runG x.bs (x.ws.map BitVec.toNat) x.g0).isSome
    rw [hbs, hws, hg0]; exact ConLecheX86.Compose.Supply.PartFlags.runG_isSome
  · have h := himg
    rw [hst] at h ⊢
    exact ConLecheX86.Model.Store.FrontPads2.empty2 h

end ConLecheX86.F2.Compose.Supply.PartFlags
