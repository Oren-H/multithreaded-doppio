import ConLecheX86.F2.Prove.F5c.ILPGoCuts
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.F2.Store.Link2
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F5c.ILPGoOut
import X86WP.Heap.Words

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2)
open ConLecheX86.Prove.F5c (kILP WalkCells StackCells StackFit)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 stackCells_below)
open ConLecheX86.Prove.F5c.ILPGo.Out (SlotRest slot_cells slot_join fr_addr region7)

namespace ConLecheX86.F2.Prove.F5c.ILPGo.Out

open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.ILPGo

/-! ## The model: the slot write is the model's put, and the written result decodes -/

/-- **The text's slot write is the model's `ILPS.put`**: the model state of the ghost state `ls` with the slot of
`h` (the visited handle) set to `(h, r)` is the model state of the area after `wPut` of `(h, gen, r)` at the
visit's slot. -/
theorem ms_put {V : Tables2} (x : LPArgs V) (ls : LS V) (t : MachineData) (r : Nat)
    (hlen : ls.ws.length = aWords) (hr : r < 2 ^ 32) :
    (LS.ms x ls).put (hOf t) r =
      { st := ls.st, tab := lpTabOf x.gen (wPut ls.ws (slotIx t) t.regs.rdi.toBitVec x.gen (BitVec.ofNat 32 r)) } := by
  have hs : ilpSlot (hOf t) = slotOf t.regs.rdi.toBitVec := by
    show slotOf (BitVec.ofNat 64 t.regs.rdi.toBitVec.toNat) = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hres : (BitVec.ofNat 32 r).toNat = r := by rw [BitVec.toNat_ofNat]; lia
  show ({ st := ls.st, tab := fun i => if i = ilpSlot (hOf t) then some (hOf t, r) else lpTabOf x.gen ls.ws i } :
    ILPS) = _
  congr 1
  funext i
  rw [show slotIx t = kslot kILP (slotOf t.regs.rdi.toBitVec) from rfl, lpTabOf_put hlen (slotOf_lt _), hs, hres]

/-- `ilpOut` gave an answer: the arm's answer, the slot written. -/
theorem ilpOut_inv {h r : Handle} {X : Option (Handle × ILPS)} {s' : ILPS} (he : ilpOut h X = some (r, s')) :
    ∃ s3, X = some (r, s3) ∧ s' = s3.put h r := by
  cases X with
  | none => simp only [ilpOut, reduceCtorEq] at he
  | some p =>
    obtain ⟨r0, s0⟩ := p
    simp only [ilpOut, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨s0, rfl, rfl⟩

/-- The probe's hit is a table entry. -/
theorem hit_tab {s : ILPS} {h r : Handle} (hh : s.hit h = some r) : ∃ k, s.tab (ilpSlot h) = some (k, r) := by
  unfold ILPS.hit at hh
  cases he : s.tab (ilpSlot h) with
  | none => simp only [he, reduceCtorEq] at hh
  | some p =>
    obtain ⟨k, r0⟩ := p
    simp only [he] at hh
    by_cases hk : k = h
    · rw [if_pos hk] at hh
      cases hh
      exact ⟨k, rfl⟩
    · rw [if_neg hk] at hh
      cases hh

/-- The handle a successful `intern2` returns holds its node in the store it leaves (found: by `WF`'s index,
the store unchanged; added: at the placed handle). -/
theorem intern2_node {st st' : Store} {v : Node} {h : Handle} (hi : st.intern2 v = some (h, st'))
    (hwf : st'.WF) : st'.node? h = some v := by
  rcases ConLecheX86.Link.intern2_cases hi with ⟨hidx, rfl⟩ | ⟨_, _, _, rfl, rfl⟩
  · exact (hwf.index v h).mp hidx
  · exact ConLecheX86.Link.addNode2_node_place st v

/-- **The walk's answer decodes in the store it leaves** (what `LPTabDec.put` needs of the written
result), from the walk's equation with the slot write at the end: a hit's answer is a table entry, a leaf's is the
visited handle, every other arm's is the handle of its last intern. -/
theorem goT_res_decodes {ks us : List Handle} {h r : Handle} {s s3 : ILPS}
    (hrun : instLPGoTF2 ks us h s = some (r, s3.put h r)) (hwf : s3.st.WF)
    (hd : (s.st.decodeE h).isSome) (htab : LPTabDec s.st s.tab) : (s3.st.decodeE r).isSome := by
  have hself : ∀ r0, some (r0, s) = some (r, s3.put h r) → (s.st.decodeE r0).isSome →
      (s3.st.decodeE r).isSome := by
    intro r0 he hr0
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, hs⟩ := he
    have e1 := congrArg ILPS.st hs
    have e : s3.st = s.st := e1.symm
    rw [e]
    exact hr0
  have hmk : ∀ (s2 : ILPS) (v : NodeE), ilpOut h (s2.internF2 v) = some (r, s3.put h r) →
      (s3.st.decodeE r).isSome := by
    intro s2 v he
    obtain ⟨s4, hX, hput⟩ := ilpOut_inv he
    have e1 := congrArg ILPS.st hput
    have e : s3.st = s4.st := e1
    have hi : s2.st.intern2 (.e v) = some (r, s4.st) := (internF2_inv hX).1
    rw [e] at hwf ⊢
    exact hwf.decodes_node (intern2_node hi hwf)
  rw [instLPGoTF2.eq_def] at hrun
  repeat' (split at hrun)
  all_goals first
    | (simp only [reduceCtorEq] at hrun; done)
    | (simp only [ilpOut, reduceCtorEq] at hrun; done)
    | exact hself _ hrun hd
    | exact hmk _ _ hrun
    | (obtain ⟨k, hk⟩ := hit_tab ‹s.hit h = some _›
       exact hself _ hrun (htab _ _ _ hk))

/-- **The facts of the post at `inst_lparams_go__out`**: the walk with the slot write done is the contract's walk
equation at the area after `wPut`; the area keeps its length and its stamps; the table's results decode; the live
slots of kind 0 are the call's (the put writes kind 14, `LiveFrom.put_ne`). -/
theorem out_facts {V : Tables2} {x : LPArgs V} {t : MachineData} {r : Nat} {ls : LS V} {S : BitVec 64}
    (htab0 : LPTabDec x.st (lpTabOf x.gen x.ws)) (hdec : ∃ E, x.st.decodeE t.regs.rdi.toBitVec.toNat = some E)
    (hrun : instLPGoTF2 x.L.ksL x.L.vsL (hOf t) (LS.ms x (LS.ofArgs x)) = some (r, (LS.ms x ls).put (hOf t) r))
    (hr32 : r < 2 ^ 32) (hls : LS.OK x S ls) :
    instLPGoTF2 x.L.ksL x.L.vsL t.regs.rdi.toBitVec.toNat { st := x.st, tab := lpTabOf x.gen x.ws } =
        some (r,
          { st := ls.st
            tab := lpTabOf x.gen (wPut ls.ws (slotIx t) t.regs.rdi.toBitVec x.gen (BitVec.ofNat 32 r)) }) ∧
      (wPut ls.ws (slotIx t) t.regs.rdi.toBitVec x.gen (BitVec.ofNat 32 r)).length = aWords ∧
      StampsLe x.gen (wPut ls.ws (slotIx t) t.regs.rdi.toBitVec x.gen (BitVec.ofNat 32 r)) ∧
      LPTabDec ls.st (lpTabOf x.gen (wPut ls.ws (slotIx t) t.regs.rdi.toBitVec x.gen (BitVec.ofNat 32 r))) ∧
      LiveFrom 0 x.gen x.ws x.gen (wPut ls.ws (slotIx t) t.regs.rdi.toBitVec x.gen (BitVec.ofNat 32 r)) := by
  have hj : 2 * slotIx t + 1 < ls.ws.length := by rw [hls.len]; exact kslot_ilp_lt (slotOf_lt _)
  have hres : (BitVec.ofNat 32 r).toNat = r := by rw [BitVec.toNat_ofNat]; lia
  have hd0 : ((LS.ms x (LS.ofArgs x)).st.decodeE (hOf t)).isSome := by
    obtain ⟨E, hE⟩ := hdec
    show (x.st.decodeE t.regs.rdi.toBitVec.toNat).isSome
    rw [hE]
    rfl
  have hd : (ls.st.decodeE r).isSome := goT_res_decodes hrun hls.img.wf2.toWF hd0 htab0
  refine ⟨?_, by rw [length_wPut]; exact hls.len, stamps_put hls.stamps _ hj _ _, ?_,
    hls.live.put_ne (k' := kILP) (by decide) (slotOf_lt _) _ _ _⟩
  · rw [← ms_put x ls t r hls.len hr32]
    exact hrun
  · exact LPTabDec.put hls.len (slotOf_lt _) hls.tab _ (by rw [hres]; exact hd)

/-! ## The frame and the memory at the cut, from the block's own stack pointer -/

theorem lpMem_eq {V : Tables2} (x : LPArgs V) (B S r : BitVec 64) (img : StoreImg2) (vi : V.Img) (gen : BitVec 32)
    (ws : List (BitVec 64)) :
    LPMem x B S r img vi gen ws = (StoreCells2 B S img ∗ V.cells S vi ∗ x.L.cells ∗ LimitCell S x.lim ∗
      (((S + 532#64) ↦₃₂ gen) ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗ (x.wbase ↦₆₄* ws)) ∗ StackCells x.lo r) := rfl

/-- The slot address with kind 14's offset is the area's byte `16 * slotIx t`. -/
theorem slotAddr_off {V : Tables2} (x : LPArgs V) (t : MachineData) :
    slotAddr x t + 14680064#64 = x.wbase + BitVec.ofNat 64 (16 * slotIx t) := by
  have h0 : 16 * slotOf t.regs.rdi.toBitVec + 14680064 = 16 * slotIx t := by
    show _ = 16 * (14 * 65536 + slotOf t.regs.rdi.toBitVec); lia
  unfold slotAddr
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, h0]

/-- The three-word frame's addresses from the block's stack pointer `r` (= the entry's `- 24`). -/
theorem fr3_addr {r t : BitVec 64} (h : r = t - BitVec.ofNat 64 24) :
    t = r + 24#64 ∧ t - 8#64 = r + 16#64 ∧ t - 16#64 = r + 8#64 ∧ t - 24#64 = r := by
  subst h; refine ⟨?_, ?_, ?_, ?_⟩ <;> ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)

theorem mem3_eq {V : Tables2} (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ls : LS V) :
    Mem3 x R ra t ls = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ slotAddr x t) ∗
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec)) ∗ StackCells x.lo (t.regs.rsp.toBitVec - 24#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls.img ∗ V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗
        LimitCell t.regs.r14.toBitVec x.lim ∗
        (((t.regs.r14.toBitVec + 532#64) ↦₃₂ x.gen) ∗ ((t.regs.r14.toBitVec + 928#64) ↦₆₄ x.wbase) ∗
          (x.wbase ↦₆₄* ls.ws))) ∗ R) := rfl

theorem mem3_out0 {V : Tables2} {x : LPArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {ls : LS V}
    {r S A0 : BitVec 64} (hr : r = t.regs.rsp.toBitVec - BitVec.ofNat 64 24)
    (hS : S = t.regs.r14.toBitVec) (hA : A0 - 14680064#64 = slotAddr x t) (hj : 2 * slotIx t + 1 < ls.ws.length) :
    Mem3 x R ra t ls ⊢
      ((r + 24#64) ↦₆₄ ra.toBitVec) ∗ ((r + 16#64) ↦₆₄ t.regs.rdi.toBitVec) ∗ ((r + 8#64) ↦₆₄ (A0 - 14680064#64)) ∗
      (r ↦₆₄ t.regs.r13.toBitVec) ∗ ((S + 532#64) ↦₃₂ x.gen) ∗ (A0 ↦₆₄ wKey ls.ws (slotIx t)) ∗
      ((A0 + 8#64) ↦₃₂ wGen ls.ws (slotIx t)) ∗ ((A0 + 12#64) ↦₃₂ wRes ls.ws (slotIx t)) ∗
      (StackCells x.lo r ∗ StoreCells2 t.regs.r15.toBitVec S ls.img ∗ V.cells S ls.vi ∗ x.L.cells ∗
        LimitCell S x.lim ∗ ((S + 928#64) ↦₆₄ x.wbase) ∗ SlotRest x.wbase ls.ws (slotIx t) ∗ R) := by
  have hA0 : A0 = x.wbase + BitVec.ofNat 64 (16 * slotIx t) := by
    rw [← slotAddr_off x t, ← hA, BitVec.sub_add_cancel]
  obtain ⟨e0, e1, e2, e3⟩ := fr3_addr hr
  rw [mem3_eq, e1, e2, e3, e0, ← hS, ← hA, slot_cells x.wbase A0 ls.ws (slotIx t) hA0 hj]
  xent

/-- The three-word frame's 24 bytes as three 8-byte regions. -/
theorem region3 (r : BitVec 64) :
    memRegion r 24 = memRegion r 8 ∗ (memRegion (r + 8#64) 8 ∗ memRegion (r + 16#64) 8) := by
  have e : ∀ (a : BitVec 64) (n : Nat), n + 8 ≤ 2 ^ 64 →
      memRegion a (8 + n) = memRegion a 8 ∗ memRegion (a + 8#64) n := fun a n h => memRegion_split a 8 n (by lia)
  have a16 : r + 8#64 + 8#64 = r + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  calc memRegion r 24 = memRegion r (8 + 16) := rfl
    _ = memRegion r 8 ∗ memRegion (r + 8#64) (8 + 8) := e r 16 (by lia)
    _ = _ := by rw [e (r + 8#64) 8 (by lia), a16]

end ConLecheX86.F2.Prove.F5c.ILPGo.Out

namespace ConLecheX86.F2.Prove.F5c.ILPGo

open ConLecheX86.F2.Prove.F5c ConLecheX86.F2.Prove.F5c.ILPGo.Out

variable [XHost]

set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
/-- **The region of `inst_lparams_go__out`**: from the cut `.out r ls` (the three-word frame) every run returns
with the walk's post: the model's answer `r`, the ghost store `ls.st`, the area after the put of `(h, gen, r)`,
whose image is the model's table after the walk. -/
theorem r_out {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F5c.ILPCode.code k) (H : Hyps V dm N)
    (x : LPArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (r : Nat) (ls : LS V) :
    (cuts V N x R ra t).Region ((goCb V N).Outcome 0 x R ra t) (.out r ls) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlimt⟩, hrun, hrax, hr32, hls⟩ := hpre
  obtain ⟨hdf0, ⟨⟨hpreX, htab0, hrbx, hrbp, hr12, hrdi, hdec, hlp, hfit⟩, hN⟩, ⟨hsacc, hvacc0, hlacc, hwA, hsa⟩,
    hal⟩ := id hF
  have hslack : cStackSlack = 331776 := rfl
  have hlo24 : x.lo.toNat + 24 ≤ t.regs.rsp.toBitVec.toNat := by have := hfit.1; lia
  obtain ⟨hrs, hws⟩ := StackArea.guard hsa (slack := 24) hlo24
  rw [← hsp] at hrs hws
  have hS : WrOK s.regs.r14.toBitVec 4096 := by rw [h14]; exact hsacc.1
  have hi := slotOf_lt t.regs.rdi.toBitVec
  have hj : 2 * slotIx t + 1 < ls.ws.length := by
    rw [hls.len]; show 2 * (14 * 65536 + slotOf t.regs.rdi.toBitVec) + 1 < 16 * 131072
    have : slotOf t.regs.rdi.toBitVec < 65536 := hi
    lia
  have hwA' : WrOK (slotAddr x t + 14680064#64) 16 := by
    rw [slotAddr_off]
    refine hwA.sub _ _ ?_
    show 16 * (14 * 65536 + slotOf t.regs.rdi.toBitVec) + 16 ≤ 8 * (16 * 131072)
    have : slotOf t.regs.rdi.toBitVec < 65536 := hi
    lia
  obtain ⟨A, hAe⟩ : ∃ A, slotAddr x t + 14680064#64 = A := ⟨_, rfl⟩
  have hAc : A - 14680064#64 = slotAddr x t := by rw [← hAe, BitVec.add_sub_cancel]
  have hA : A = x.wbase + BitVec.ofNat 64 (16 * slotIx t) := by rw [← hAe]; exact slotAddr_off x t
  rw [hAe] at hwA'
  refine ConLecheX86.Prove.F5c.ILPGo.Out.wpS_ent (mem3_out0 hsp (congrArg UInt64.toBitVec h14) hAc hj) ?_
  clear hAe hAc
  obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := out_facts (S := t.regs.r14.toBitVec) htab0 hdec hrun hr32 hls
  have e0 := (fr3_addr hsp).1
  as_aux_lemma =>
    xrunH hk
    xend
    have hres : BitVec.setWidth 32 s.regs.rax.toBitVec = BitVec.ofNat 32 r := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrax]
    rw [hres] at hm
    refine go_ret ls.st ls.img ls.vi (wPut ls.ws (slotIx t) t.regs.rdi.toBitVec x.gen (BitVec.ofNat 32 r))
      (by
        first
          | (show s.regs.rsp.toBitVec + 32#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
          | (simp only [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)))
      hdf ⟨hbx, hbp, h12, rfl, h14, h15⟩ hkept
      ⟨by rw [hrax]; exact hf0, hls.img, hls.vok, hls.vacc, hls.step, hf1, hf2, hf3, hf4⟩ ?_
    rw [lpMem_eq, stackCells_below (n := 24) hlo24, ← slot_join x.wbase A ls.ws (slotIx t) hA hj, ← hsp, region3,
      ← congrArg UInt64.toBitVec h14, e0]
    xsep hm

end ConLecheX86.F2.Prove.F5c.ILPGo
