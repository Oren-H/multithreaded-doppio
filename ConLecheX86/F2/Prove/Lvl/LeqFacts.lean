import ConLecheX86.Prove.Lvl.LeqFacts
import ConLecheX86.F2.Prove.Lvl.LvlLemmas
import ConLecheX86.F2.Prove.Lvl.LeqModel
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Prove.F5c.Contracts
import ConLecheX86.F2.Prove.F7.Knot

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link

namespace ConLecheX86.F2.Prove.Lvl.LvlC

open ConLecheX86.Prove.Lvl.LvlC (IsL lo32 hi32 dec32 cSlack LArg ocode isL_of_decodeL)

/-- **A store step keeps the lsimp relation** (the memo unchanged): an old level node's cell (unit `g + 4`) is kept
(`Grow2`), a new level node's cache word 2 is 0 (`StoreStep2`), so its low unit is 0; no memo entry is at a new node
(`dom`). -/
theorem LsRel.step {σ : RState} {img img' : StoreImg2} {st' : Store} (hl : LsRel σ img.us)
    (hok : StoreImgOK2 σ.store img) (hs : ConLecheX86.F2.Prove.F7.StoreStep2 σ.store st' img img')
    (hx : σ.store.Ext st') :
    LsRel { σ with store := st' } img'.us := by
  refine ⟨fun g hgl => ?_, fun g w hgw => (hl.dom g w hgw).ext hx, fun a b hab => ?_⟩
  · show σ.lsimp.get? g = dec32 (img'.us.getD (g + 4) 0#32).toNat
    cases he : σ.store.nodes[g]? with
    | some ent =>
      have hgl' := hgl.back hx he
      have hsp := IsL.span2 hok.wf2 hgl'
      have hold : img'.us.getD (g + 4) 0 = img.us.getD (g + 4) 0 := hs.1.old (g + 4) (by rw [hok.top]; omega)
      have hold' : img'.us.getD (g + 4) 0#32 = img.us.getD (g + 4) 0#32 := hold
      rw [hold']
      exact hl.cell g hgl'
    | none =>
      obtain ⟨ent', he', v, hv⟩ := hgl.entry
      have hnone : σ.lsimp.get? g = none := by
        cases hw : σ.lsimp.get? g with
        | none => rfl
        | some w =>
          obtain ⟨e2, he2, -⟩ := (hl.dom g w hw).entry
          rw [he] at he2; cases he2
      have hmem : 2 ∈ ConLecheX86.F2.Prove.F7.cacheWords2 ent'.node := by
        rw [hv]; cases v <;> exact List.mem_singleton_self 2
      have h0 : u64At img'.us (g + 2 * 2) = 0#64 := hs.2.1 g ent' he' he 2 hmem
      have hlo := WordsU.u64At_lo img'.us (g + 2 * 2)
      rw [h0] at hlo
      have e4 : g + 2 * 2 = g + 4 := by omega
      rw [e4] at hlo
      rw [hnone, ← hlo]; rfl
  · obtain ⟨lu, h1, h2⟩ := hl.back a b hab
    exact ⟨lu, decodeL_ext hx h1, decodeL_ext hx h2⟩

theorem LPost.subst {V : Tables2} {S : BitVec 64} {σ : RState} {img img' : StoreImg2} {vi' : V.Img}
    {p z u h : Nat} {st' : Store} {P : Name} {Z U : Level} (hl : LsRel σ img.us) (hok : StoreImgOK2 σ.store img)
    (hp : σ.store.decodeN p = some P) (hz : σ.store.decodeL z = some Z) (hu : σ.store.decodeL u = some U)
    (hs : substLWF2 σ.store [p] [z] u = some (h, st')) (hok' : StoreImgOK2 st' img') (hv : V.ok st' img' vi')
    (ha : V.acc S vi') (hst : ConLecheX86.F2.Prove.F7.StoreStep2 σ.store st' img img') :
    LPost V S σ { σ with store := st' } img img' vi' ∧ st'.decodeL h = some (U.subst [P] [Z]) := by
  have hzl : σ.store.decodeLList [z] = some [Z] := by
    show opt2 List.cons (σ.store.decodeL z) (some []) = some [Z]
    rw [hz]; rfl
  obtain ⟨-, hx, hd⟩ := substLW_spec_extF2 U u σ.store h st' hok.wf (.cons hp .nil) hzl hu hs
  obtain ⟨-, hgr, -⟩ := substLW_specF2 U u σ.store h st' hok.wf (.cons hp .nil) hzl hu hs
  exact ⟨⟨hok', hv, ha, hl.step hok hst hx, LGrow.of_grow hst.1, hx, rfl,
    fun g ent h1 h2 w hw => Or.inl (hst.2.1 g ent h1 h2 w hw), hst.2.2.1, hgr.natRes, hgr.strRes, hst.2.2.2.2.2⟩, hd⟩

/-- A level node of a store with an image lies below `2^32`. -/
theorem IsL.lt32 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : IsL st h) :
    h < 2 ^ 32 := by
  have := IsL.span2 hok.wf2 hl
  have := hok.wf2.top_le
  have := hok.wf2.cap_le
  omega

theorem decodeL_lt32 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {l : Level}
    (hd : st.decodeL h = some l) : h < 2 ^ 32 :=
  IsL.lt32 hok (isL_of_decodeL hd)

/-- The node read of a level node of the current store: six units inside the
arena, the tag in the low byte of unit `h`, the fields at units (`FieldsOK2`), below `2^32`. -/
theorem lnodeI {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeL}
    (hv : st.viewL? h = some v) :
    h + 6 ≤ img.us.length ∧ fld (hdrAt img.us h) 0 8 = tagOf (.l v) ∧ FieldsOK2 img.us h (.l v) ∧
      h < 2 ^ 32 :=
  have h3 := ConLecheX86.F2.Prove.Lvl.Zeroness.lnode hok.wf2 hok.arena hv
  ⟨h3.1, h3.2.1, h3.2.2, IsL.lt32 hok ⟨v, hv⟩⟩

end ConLecheX86.F2.Prove.Lvl.LvlC
