import ConLecheX86.Hand.Prove.F5c.ILPXCuts2
import ConLecheX86.F2.Prove.F5c.LPModelT
import ConLecheX86.Hand.Lx.ModelT
import ConLecheX86.F2.Prove.F5c.LPModelG
import ConLecheX86.Hand.Prove.F5c.ILPXLetH2
import ConLecheX86.F2.Prove.Walk.LiftGoFacts
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.Prove.Walk.LiftModel
import ConLecheX86.Prove.F5c.ILPGoApp

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store ConLecheX86.Prove.Exit
open ConLecheX86.Prove.Walk
open ConLecheX86.Prove.F7 (cStackSlack LimitCell)
open ConLecheX86.F2.Prove.F7 (StoreStep2 cacheWords2)
open ConLecheX86.Prove.F5c (LPLists ULoc WalkCells StackCells StackFit LvOK u32Of)
open ConLecheX86.Prove.F5c.ILPGo (Frame7 bufAt IsBin any_frame any_absorb stackCells_split)

namespace ConLecheX86.Hand.Prove.F5c.ILPX.Bin

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX ConLecheX86.Hand.Lx

/-- The units of a binder node the arm reads: units `h+1` (`ty`) and `h+2` (`b`), the span, the handle's width, the
children decode. -/
theorem bin_facts {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h ty b : Nat} (hv : IsBin st h ty b) :
    img.us.getD (h + 1) 0 = BitVec.ofNat 32 ty ∧ img.us.getD (h + 2) 0 = BitVec.ofNat 32 b ∧
      h + 3 ≤ img.us.length ∧ h < 2 ^ 32 ∧ (st.decodeE ty).isSome ∧ (st.decodeE b).isSome := by
  rcases hv with hv | hv
  · obtain ⟨-, ⟨f1, f2⟩, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
    obtain ⟨k1, k2⟩ := ConLecheX86.Prove.Walk.kids_lam hok.wf hv
    rw [units_small rfl] at hspan
    exact ⟨f1, f2, hspan, hh32, k1, k2⟩
  · obtain ⟨-, ⟨f1, f2⟩, hspan, hh32⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
    obtain ⟨k1, k2⟩ := ConLecheX86.Prove.Walk.kids_forallE hok.wf hv
    rw [units_small rfl] at hspan
    exact ⟨f1, f2, hspan, hh32, k1, k2⟩

/-- A binder node stays one in a grown store. -/
theorem isBin_ext {st st' : Store} (hx : Ext st st') {h ty b : Nat} (hv : IsBin st h ty b) : IsBin st' h ty b :=
  hv.imp hx.viewE? hx.viewE?

/-- The header's tag byte (`cmpb $6, 0(%r15,%r13,4)`): byte 0 of the header unit of a node in the image. -/
theorem tag_byte {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
  show BitVec.setWidth 8 (img.us.getD h 0) = _
  obtain ⟨⟨res, hh⟩, -⟩ := ConLecheX86.F2.Prove.Walk.LiftGo.node_words hok hv
  have ht : (img.us.getD h 0).toNat % 256 = tagOf (.e v) := by
    have h1 := hh.tag
    have hl := (img.us.getD h 0).isLt
    simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.reducePow, Nat.div_one] at h1 hl
    lia
  have hlt : tagOf (.e v) < 256 := by cases v <;> simp [tagOf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  rw [ht, Nat.mod_eq_of_lt hlt]

variable [XHost]

/-- A give-up of a callee is the walk's give-up. -/
theorem giveup_E {V : Tables2} {N : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {t : MachineData} {n : Nat}
    (a' : Int64) (s'' : MachineData) (hg : GiveUp a') (h14 : s''.regs.r14 = t.regs.r14)
    (h15 : s''.regs.r15 = t.regs.r15) (hdf : s''.df = false) (hk : Kept t s'') (hm : s''.dmem ⊨ anyHeap ∗ R) :
    Runs a' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n) :=
  Runs.done (Or.inl (go_exh hg h14 h15 hdf hk hm))

set_option maxHeartbeats 4000000 in
/-- **A maker call** (`callq st_mk_app` / `st_mk_lam` / `st_mk_pi`, the contract `binC mk` with `mk` interning
`node c1 c2` by the store's find-first `internE2`) from a state framed 56 bytes below the entry, with the ghost state
`ls` and `Mem7` at it, the two children in `rdi`, `rsi`: after its return the continuation gets the maker's answer in
`rax`, the new ghost state (`LS.OK.ofMk`, the other tables kept by `hkeep`; a 12-byte node has no cache word,
`cacheWords2 = []`) and `Mem7` at it; a give-up of the maker is the walk's. -/
theorem mk_call {V : Tables2} {N n : Nat} {x : GXArgs V} {R : SepProp} {ra : Int64} {t s : MachineData}
    {ls : LS V} {w0 w1 w2 w3 : BitVec 64} {c1 c2 : Nat}
    {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop} {P : SepProp}
    {mk : Store → Handle → Handle → Option (Handle × Store)} {node : Handle → Handle → NodeE} {e : Int64}
    (hc : (ConLecheX86.F2.Prove.Store.binC mk).Meets 0 e)
    (hmk : ∀ st f a, mk st f a = st.internE2 (node f a))
    (hcw : ∀ f a, cacheWords2 (.e (node f a)) = [])
    (hkids : ∀ (st : Store) f a, (st.decodeE f).isSome → (st.decodeE a).isSome → st.KidsOK (.e (node f a)))
    (hkeep : ∀ {st st' : Store} {img img' : StoreImg2} {vi : V.Img} {f a h : Handle},
      mk st f a = some (h, st') → StoreImgOK2 st img → StoreImgOK2 st' img' → Grow2 img img' →
      V.ok st img vi → V.ok st' img' vi)
    (htgt : ∀ m, SepProp.Satisfies P m → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := m } pr e.toBitVec)
    (hF : Frame V N x t 56 s) (hls : LS.OK x t.regs.r14.toBitVec ls)
    (hdi : s.regs.rdi.toBitVec.toNat = c1) (hsi : s.regs.rsi.toBitVec.toNat = c2)
    (hd1 : (ls.st.decodeE c1).isSome) (hd2 : (ls.st.decodeE c2).isSome)
    (hP : P ⊢ Mem7 x R ra t ls w0 w1 w2 w3)
    (hret : ∀ (s' : MachineData) (r : Nat) (st' : Store) (img' : StoreImg2),
        (afterCall s s').regs.rax.toBitVec.toNat = r → mk ls.st c1 c2 = some (r, st') → r < 2 ^ 32 →
        LS.OK x t.regs.r14.toBitVec ⟨st', img', ls.vi, ls.lxws⟩ →
        wpS rest Q (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n))
          (afterCall s s') (SepProp.Satisfies (Mem7 x R ra t ⟨st', img', ls.vi, ls.lxws⟩ w0 w1 w2 w3))) :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q
      (fun e' s'' => Runs e' s'' ((cuts V N x R ra t).Tgt ((goCbX V N).Outcome 0 x R ra t) n)) s
      (SepProp.Satisfies P) := by
  obtain ⟨hsp, -, -, -, h14, h15, hdf, hkept, ⟨-, ⟨⟨hpx, -, -, -, -, -, -, -, -, -, -, hfit⟩, -⟩,
    ⟨⟨hsacc, -, -, -, harea⟩, -⟩, hal⟩, hlim⟩ := hF
  have hslack : x.lo.toNat + cStackSlack ≤ x.lim.toNat := hfit.1
  have hcs : cStackSlack = 331776 := rfl
  have htl := t.regs.rsp.toBitVec.isLt
  have hs56 : s.regs.rsp.toBitVec.toNat = t.regs.rsp.toBitVec.toNat - 56 := by
    rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
  have hs8 : (s.regs.rsp.toBitVec - 8#64).toNat = t.regs.rsp.toBitVec.toNat - 64 := by
    rw [BitVec.toNat_sub, hs56]; simp only [BitVec.toNat_ofNat]; lia
  have harea' : StackArea x.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 64) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 64 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hsplit : StackCells x.lo s.regs.rsp.toBitVec =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ StackCells x.lo (s.regs.rsp.toBitVec - 8#64) :=
    stackCells_split (by lia)
  have hm7 : ∀ ls' : LS V, Mem7 x R ra t ls' w0 w1 w2 w3 = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      Pushed x t w0 w1 w2 w3 ∗ StackCells x.lo (t.regs.rsp.toBitVec - 56#64) ∗
      ((StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec ls'.img ∗ V.cells t.regs.r14.toBitVec ls'.vi ∗
        x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗ WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls'.lxws) ∗ R) :=
    fun _ => rfl
  refine wpS_callR' htgt hc (x := ⟨ls.st, ls.img, c1, c2⟩)
    (F := (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R)) (D := 8) (by lia) (by decide)
    ?_ ?_ hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine entails_trans hP ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R)))
    rw [hm7, ← hsp, hsplit, h15, h14]
    xent
  · show s.regs.rsp.toBitVec.toNat % 16 = 0
    lia
  · exact ⟨hls.img, hd1, hd2, hdi, hsi⟩
  ·
    intro s' _
    refine ConLecheX86.Prove.F5c.ILPGo.App.wpS_open fun st' =>
      ConLecheX86.Prove.F5c.ILPGo.App.wpS_open fun img' => ConLecheX86.Prove.F5c.ILPGo.App.wpS_pure ?_
    rintro ⟨hrun, hok', hg⟩
    have hi : ls.st.intern2 (.e (node c1 c2)) = some ((afterCall s s').regs.rax.toBitVec.toNat, st') := by
      have := hrun; rw [hmk] at this; exact this
    have hvok' := hkeep hrun hls.img hok' hg hls.vok
    have hOK := LS.OK.ofMk hls (hkids _ _ _ hd1 hd2) hi hok' hvok' hls.vacc hg (by
      intro w hw; rw [hcw] at hw; exact absurd hw (List.not_mem_nil))
    have hsp2 := ConLecheX86.Link.intern2_spec hls.img.wf (hkids _ _ _ hd1 hd2) hi
    have hdr : (st'.decodeE (afterCall s s').regs.rax.toBitVec.toNat).isSome :=
      ConLecheX86.Prove.Walk.decodeE_isSome_view hsp2.1
        (ConLecheX86.Prove.Walk.viewE_of_nodeE hsp2.2.2.1)
    have h32 := (ConLecheX86.Prove.Store.kid_facts2 hok' hdr).2.2
    refine ConLecheX86.Prove.F5c.ILPGo.App.wpS_ent ?_ (hret s' _ st' img' rfl hrun h32 hOK)
    show memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
      (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec img' ∗
      ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ Pushed x t w0 w1 w2 w3 ∗
      StackCells x.lo (s.regs.rsp.toBitVec - 8#64) ∗
      ((V.cells t.regs.r14.toBitVec ls.vi ∗ x.L.cells ∗ LimitCell t.regs.r14.toBitVec x.lim ∗
        WalkCells t.regs.r14.toBitVec x.gen x.wbase x.ws ∗ LxTCells t.regs.r14.toBitVec x.lxb ls.lxws) ∗ R))) ⊢ _
    rw [hm7, ← hsp, hsplit, h15, h14]
    xent
  ·
    rintro ra' a' s' ⟨ha, -, h14', h15', hdf', hkept'⟩ hm'
    exact Runs.done (Or.inl (go_exh (by rw [ha]; exact GiveUp.exhausted) (h14'.trans h14) (h15'.trans h15) hdf'
      (kept_trans hkept hkept') (any_absorb (any_absorb (any_absorb (any_absorb hm'))))))
  · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec ls.img
    rw [h15, h14]; exact hsacc.of_grow hls.step.1
  · show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact harea'.guard (slack := 0) (by have := harea'.1; lia)

end ConLecheX86.Hand.Prove.F5c.ILPX.Bin

namespace ConLecheX86.Hand.Prove.F5c.ILPX

open ConLecheX86.Hand.Lx

open ConLecheX86.F2.Prove.F5c ConLecheX86.Hand.Prove.F5c.ILPX.Bin

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The region of `bin`**: the binder's type `ty` read from unit `h+1`, its cutoff test; cut off it is its own
answer, else the recursive call; both reach `bin_t` with the child's answer in `rax`. -/
theorem r_bin {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.bin ty b w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, hth, hbh⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨⟨hsacc, hvacc, hlacc, hwW, harea⟩, hlxacc⟩ := id hacc
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := id hsacc
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  rw [Let.mem7_eq x R ra t _ w0 w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7, LS.ofArgs]
  obtain ⟨hf1, -, hspan, hh32, kty, -⟩ := bin_facts hpre0.1 hv
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hf1' : x.img.us.getD (s.regs.r13.toBitVec.toNat + 1) 0#32 = BitVec.ofNat 32 ty := by rw [h13']; exact hf1
  have hspan' : s.regs.r13.toBitVec.toNat + 3 ≤ x.img.us.length := by rw [h13']; exact hspan
  have hty32 : ty < 2 ^ 32 := by lia
  have hrd : (BitVec.setWidth 64 (x.img.us.getD (s.regs.r13.toBitVec.toNat + 1) 0#32)).toNat = ty :=
    unit_val hf1' hty32
  have htyl : ty + 3 ≤ x.img.us.length := (kid_facts2 hpre0.1 kty).2.1
  have hls0 : LS.OK x t.regs.r14.toBitVec (LS.ofArgs x) := LS.OK.ofArgs hpre0 hsh htab hvacc
  clear hf1 hf1'
  xrun hk
  ·
    rename_i hz
    rw [hrd] at hz
    have hlp0 := Let.lp_false hpre0.1 kty hz
    xcut (.binT ty b (LS.ofArgs x) w0 w1 w2 w3)
    · refine ⟨⟨hA, h13, hmiss⟩, hv, hth, hbh, ?_⟩
      rw [hrd]; exact Let.child_cut hls0 hty32 kty hlp0
    · exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm
  ·
    rename_i hz
    refine Let.go_call H (by xtgt) ?hA ?hB ?hS ?hr hls0 ?_ ?_ ?_ giveup_E ?_
    case hA => exact hA
    case hB => rfl
    case hS => rfl
    case hr => rfl
    · dsimp only; rw [hrd]; exact hty32
    · dsimp only; rw [hrd]; exact kty
    · dsimp only; rw [hrd] at hz ⊢; exact Let.lp_true hpre0.1 kty hz
    · intro s' ls' hch hext
      dsimp only at hch
      rw [hrd] at hch
      xrun hk
      xcut (.binT ty b ls' w0 w1 w2 w3)
      · exact ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, h13, hmiss⟩, hv, hth, hbh, hch⟩
      · exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm

set_option maxHeartbeats 4000000 in
/-- **The region of `bin_t`**: the type's answer stored to word 0 of the frame, the body `b` read from unit `h+2`,
its cutoff test; cut off it is its own answer, else the recursive call; both reach `bin_b`. -/
theorem r_binT {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b : Nat) (ls : LS V)
    (w0 w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.binT ty b ls w0 w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, hth, hbh, hch⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨⟨hsacc, hvacc, hlacc, hwW, harea⟩, hlxacc⟩ := id hacc
  obtain ⟨hen, hr32, hls, hdr⟩ := id hch
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hcs : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hrs, hws⟩ := StackArea.guard harea (slack := 56) hlo56
  rw [← hsp] at hrs hws
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc.of_grow hls.step.1
  rw [Let.mem7_eq x R ra t _ w0 w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7]
  have hv' := isBin_ext hls.ext hv
  obtain ⟨-, hf2, hspan, hh32, -, -⟩ := bin_facts hls.img hv'
  obtain ⟨-, -, -, -, -, kb⟩ := bin_facts hpre0.1 hv
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hf2' : ls.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32 = BitVec.ofNat 32 b := by rw [h13']; exact hf2
  have hspan' : s.regs.r13.toBitVec.toNat + 3 ≤ ls.img.us.length := by rw [h13']; exact hspan
  have hb32 : b < 2 ^ 32 := by lia
  have hrd : (BitVec.setWidth 64 (ls.img.us.getD (s.regs.r13.toBitVec.toNat + 2) 0#32)).toNat = b :=
    unit_val hf2' hb32
  have kb' := isSome_ext hls.ext kb
  have hbl : b + 3 ≤ ls.img.us.length := (kid_facts2 hls.img kb').2.1
  have hrax : s.regs.rax.toBitVec.toNat < 2 ^ 32 := hr32
  have hgr : GrowsTo x.st s.regs.rax.toBitVec.toNat ls.st := ⟨hls.img.wf, hls.ext, hdr⟩
  have e0 := ConLecheX86.Prove.F5c.ILPGo.Let.ofNat_toNat64 s.regs.rax.toBitVec
  clear hf2 hf2'
  xrun hk
  ·
    rename_i hz
    rw [hrd] at hz
    have hlp0 := Let.lp_false hls.img kb' hz
    xcut (.binB ty b s.regs.rax.toBitVec.toNat (LS.msX x ls) ls w1 w2 w3)
    · refine ⟨⟨hA, h13, hmiss⟩, hv, hth, hbh, hen, hrax, hgr, ?_, Ext.refl _⟩
      rw [hrd]; exact Let.child_cut hls hb32 kb' hlp0
    · rw [e0]
      refine Let.mem7_of (B := s.regs.r15.toBitVec) (S := s.regs.r14.toBitVec) hr (by rw [h15]) (by rw [h14]) ?_
      simp only [Let.M7]; xsep hm
  ·
    rename_i hz
    refine ConLecheX86.Prove.F5c.ILPGo.Let.wpS_ent (P' := Let.M7 x R ra t s.regs.r15.toBitVec s.regs.r14.toBitVec s.regs.rsp.toBitVec ls
      s.regs.rax.toBitVec w1 w2 w3) (by simp only [Let.M7]; xent) ?_
    refine Let.go_call H (by xtgt) ?hA ?hB ?hS ?hr hls ?_ ?_ ?_ giveup_E ?_
    case hA => exact hA
    case hB => rfl
    case hS => rfl
    case hr => rfl
    · dsimp only; rw [hrd]; exact hb32
    · dsimp only; rw [hrd]; exact kb'
    · dsimp only; rw [hrd] at hz ⊢; exact Let.lp_true hls.img kb' hz
    · intro s' ls' hch' hext'
      dsimp only at hch'
      rw [hrd] at hch'
      xrun hk
      xcut (.binB ty b s.regs.rax.toBitVec.toNat (LS.msX x ls) ls' w1 w2 w3)
      · exact ⟨⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, h13, hmiss⟩, hv, hth, hbh, hen, hrax, hgr,
          hch', hext'⟩
      · rw [e0]; exact Let.mem7_of hr (by rw [h15]) (by rw [h14]) hm

set_option maxHeartbeats 4000000 in
/-- **The region of `bin_b`**: the two answers to the maker the header's tag picks (`st_mk_lam` at tag 6,
`st_mk_pi` else), then the jump to `out` with the model's answer of the binder arm (`gx_lam_run`,
`gx_forallE_run`). -/
theorem r_binB {V : Tables2} {dm N k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F5c.ILPXCode2.code k)
    (H : Hyps V dm N) (x : GXArgs V) (R : SepProp) (ra : Int64) (t : MachineData) (ty b ty' : Nat) (s1 : ILPX)
    (ls : LS V) (w1 w2 w3 : BitVec 64) :
    (cuts V N x R ra t).Region ((goCbX V N).Outcome 0 x R ra t) (.binB ty b ty' s1 ls w1 w2 w3) := by
  xenter hk
  obtain ⟨⟨hA, h13, hmiss⟩, hv, hth, hbh, h1, hty'32, hg1, hch, hext⟩ := hpre
  obtain ⟨hsp, hbx, hbp, h12, h14, h15, hdf, hkept, hF, hlim⟩ := id hA
  obtain ⟨tdf, ⟨⟨hpre0, hpairs, hsh, htab, hlxb, hrbx, hrbp, hr12, hrdi32, hdec, hlp, hfit⟩, hN⟩, hacc, hal⟩ := id hF
  obtain ⟨⟨hsacc, hvacc, hlacc, hwW, harea⟩, hlxacc⟩ := id hacc
  obtain ⟨h2, hr32, hls, hdr⟩ := id hch
  have hr : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 56#64 := by
    rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  have hcs : cStackSlack = 331776 := rfl
  have hfit1 := hfit.1
  have hlo56 : x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by lia
  obtain ⟨hrs, hws⟩ := StackArea.guard harea (slack := 56) hlo56
  rw [← hsp] at hrs hws
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hsacc.of_grow hls.step.1
  rw [Let.mem7_eq x R ra t _ _ w1 w2 w3 hr]
  rw [← h15, ← h14]
  rw [← h14] at hwS
  rw [← h15] at hwB
  simp only [Let.M7]
  have hv' := isBin_ext hls.ext hv
  obtain ⟨-, -, hspan, hh32, -, -⟩ := bin_facts hls.img hv'
  have h13' : s.regs.r13.toBitVec.toNat = hOf t := by rw [h13]
  have hspan' : s.regs.r13.toBitVec.toNat + 3 ≤ ls.img.us.length := by rw [h13']; exact hspan
  have hrax : s.regs.rax.toBitVec.toNat < 2 ^ 32 := hr32
  have hty'n := ConLecheX86.Prove.F5c.ILPGo.Let.toNat_ofNat64 (n := ty') (by lia)
  have hd1 : (ls.st.decodeE ty').isSome := isSome_ext hext hg1.2.2
  xrun hk
  ·
    rename_i hz
    rcases hv with hlam | hpi
    · have htag := tag_byte hls.img (hls.ext.viewE? hlam)
      have h6 : tagOf (.e (.lam ty b)) = 6 := rfl
      rw [h13', htag, h6] at hz
      exact absurd hz (by decide)
    refine mk_call (w0 := BitVec.ofNat 64 ty') (w1 := w1) (w2 := w2) (w3 := w3) (mk := Store.mkForallE2)
      (node := .forallE) (c1 := ty') (c2 := s.regs.rax.toBitVec.toNat)
      H.callees.pi (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) H.callees.keep.pi
      (by xtgt) hA hls (by first | exact hty'n | (dsimp only; exact hty'n))
      (by first | exact ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax |
        (dsimp only; exact ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax)) hd1 hdr ?_ ?_
    · rw [Let.mem7_eq x R ra t _ _ w1 w2 w3 hr, ← h15, ← h14]
      simp only [Let.M7]
      xent
    intro s' r st' img' hr' hrun h32 hOK
    have hi := internX_of (s := LS.msX x ls) (v := .forallE ty' s.regs.rax.toBitVec.toNat) hrun
    have hmod := gx_forallE_run (ks := x.L.ksL) (us := x.L.vsL) hmiss hpi hth hbh h1 h2 hi
    xrun hk
    xcut (.out r ⟨st', img', ls.vi, ls.lxws⟩ (BitVec.ofNat 64 ty') w1 w2 w3)
    · exact ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, hmod, hr', h32, hOK⟩
    · exact hm
  ·
    rename_i hz
    rcases hv with hlam | hpi
    · refine mk_call (w0 := BitVec.ofNat 64 ty') (w1 := w1) (w2 := w2) (w3 := w3) (mk := Store.mkLam2)
        (node := .lam) (c1 := ty') (c2 := s.regs.rax.toBitVec.toNat)
        H.callees.lam (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) H.callees.keep.lam
        (by xtgt) hA hls (by first | exact hty'n | (dsimp only; exact hty'n))
        (by first | exact ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax |
          (dsimp only; exact ConLecheX86.Prove.F5c.ILPGo.Let.zx32 hrax)) hd1 hdr ?_ ?_
      · rw [Let.mem7_eq x R ra t _ _ w1 w2 w3 hr, ← h15, ← h14]
        simp only [Let.M7]
        xent
      intro s' r st' img' hr' hrun h32 hOK
      have hi := internX_of (s := LS.msX x ls) (v := .lam ty' s.regs.rax.toBitVec.toNat) hrun
      have hmod := gx_lam_run (ks := x.L.ksL) (us := x.L.vsL) hmiss hlam hth hbh h1 h2 hi
      xrun hk
      xcut (.out r ⟨st', img', ls.vi, ls.lxws⟩ (BitVec.ofNat 64 ty') w1 w2 w3)
      · exact ⟨⟨hsp, hbx, hbp, h12, h14, h15, rfl, hkept, hF, hlim⟩, hmod, hr', h32, hOK⟩
      · exact hm
    · have htag := tag_byte hls.img (hls.ext.viewE? hpi)
      have h7 : tagOf (.e (.forallE ty b)) = 7 := rfl
      rw [h13', htag, h7] at hz
      exact absurd hz (by decide)

end ConLecheX86.Hand.Prove.F5c.ILPX
