import ConLecheX86.F2.Prove.F11.Nest.ContainerCuts
import ConLecheX86.F2.Prove.F11.Nest.ContainerLoopStrip
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Code.IbNestContainer
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Nest.Ctn
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Nest ConLecheX86.Prove.F11.Nest.Ctn

open_if_ns ConLecheX86.F2.Prove.F11

/-- **The body of a strip is live**: if `stripPis k e` answers `some (tys, rest)` (at the tier's instance `T.I`) and
`e` is a live expression node of a well-formed store, then `rest` is one. -/
theorem cl_strip_live (T : TierI) {σ0 σ' : RState} (hwf : σ0.store.WF) (k : Nat) {e : Handle}
    {tys : List Handle} {rest : Handle} (he : LiveE σ0.store e)
    (h : @stripPis RState T.I k e σ0 = .ok (some (tys, rest), σ')) : LiveE σ0.store rest :=
  cl_strip_live' T hwf k he h

theorem cl_head_tag {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) :
    fld (hdrAt img.us h) 0 8 = 4 ↔ ∃ n us, v = .const n us := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have ht := (hok.arena.node h ent he).1.tag
  rw [hnode] at ht
  have ht' : fld (hdrAt img.us h) 0 8 = ConLecheX86.Prove.Store.tagOf (Node.e v) := ht
  rw [ht']
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

theorem cl_const_name {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h n us : Handle}
    (hv : st.viewE? h = some (.const n us)) :
    (img.us.getD (h + 2) 0).toNat = n ∧ h + 8 ≤ img.us.length := by
  have hn := ConLecheX86.Link.node?_of_viewE hv
  have hkid := hok.wf.kids_lt hn n (by simp [Node.kids])
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := (hok.wf2.span h ent he).2
  rw [hnode] at hs
  simp only [Node.units, Node.small, Node.words] at hs
  have htop := hok.wf2.top_le
  have hcap := hok.wf2.cap_le
  have hlen := hok.arena.len
  have hs' : @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd h 8) st.top := by simpa using hs
  have hkid' : @LT.lt Nat instLTNat n h := hkid
  have hf := (hok.arena.node h ent he).2
  rw [hnode] at hf
  simp only [FieldsOK2] at hf
  have hlo := ConLecheX86.Prove.Store.fld_u64At_loU img.us (h + 2)
  rw [hf] at hlo
  refine ⟨?_, ?_⟩
  · rw [← hlo]
    simp only [fld, pack, BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one]
    omega
  · show @LE.le Nat instLENat (@HAdd.hAdd Nat Nat Nat instHAdd h 8) img.us.length
    omega

end ConLecheX86.F2.Prove.F11.Nest.Ctn
