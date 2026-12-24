import ConLecheX86.F2.Prove.F10.BiInit.Step
import ConLecheX86.F2.Prove.F10.BiInit.Common
import ConLecheX86.F2.Prove.F10.BiInit.MakerModel
import ConLecheX86.F2.Prove.F10.BiInit.StepMk
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model
open_if_ns ConLecheX86.Model.Builtin
open ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.F10.BiInit
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.BiInit

private theorem fl_setW64_toNat (w : BitVec 32) : (BitVec.setWidth 64 w).toNat = w.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le w.isLt (by decide))]

private theorem fl_z32 : (0#32 : BitVec 32) = 0 := rfl

private theorem fl_cons {fl : List (Handle × Nat)} {h b : Nat} (hb : b < 256) (hfl : ∀ p ∈ fl, p.2 < 256) :
    ∀ p ∈ (h, b) :: fl, p.2 < 256 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hb
  · exact hfl p hp

/-- A name node's units `h + 4`, `h + 5` lie inside the arena (a name node takes at least six units). -/
private theorem flag_name_len {st : Store} {img : StoreImg2} {h : Nat} (hok : StoreImgOK2 st img)
    (hn : (st.decodeN h).isSome) : h + 5 < img.us.length := by
  obtain ⟨nv, hnv⟩ := bi_node_of_decodeN hn
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hnv
  have h1 := (hok.wf2.span h ent hent).2
  have hw6 : 6 ≤ ent.node.units := by rw [hnode]; exact bi_name_units nv
  have h2 := hok.wf2.top_le
  have h3 := hok.arena.len
  simp only [Handle] at *
  omega

/-- **FLAG keeps the front's pads**: the write is at unit `h + 5` of the name node `h`, which has
at least six units, so it is no pad (`PadAt`: no node covers it) and not the unit below the top that follows a node's
end (`TopEdgeZ2`: the nodes do not overlap, `WF2.apart`, and lie below the top, `WF2.span`). The store is unchanged. -/
private theorem flag_pads {st : Store} {img : StoreImg2} {h : Nat} (hok : StoreImgOK2 st img)
    (hn : (st.decodeN h).isSome) (w : BitVec 32) (hf : ConLecheX86.Model.Store.FrontPads2 st img.us) :
    ConLecheX86.Model.Store.FrontPads2 st (img.us.set (h + 5) w) := by
  obtain ⟨nv, hnv⟩ := bi_node_of_decodeN hn
  obtain ⟨ent, hent, hnode⟩ := node?_eq_some hnv
  have hw6 : 6 ≤ ent.node.units := by rw [hnode]; exact bi_name_units nv
  have hsp := (hok.wf2.span h ent hent).2
  refine ⟨fun u hu hpad hl hr => ?_, fun g e he hend => ?_⟩
  · have hne : h + 5 ≠ u := fun e0 => hpad.2 h ent hent
      ⟨by ((try simp only [Handle] at *); omega), by ((try simp only [Handle] at *); omega)⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
    exact hf.1 u hu hpad hl hr
  · have hne : h + 5 ≠ st.top - 1 := by
      intro e0
      rcases Nat.lt_trichotomy h g with hlt | heq | hgt
      · have := hok.wf2.apart h ent g e hent he hlt
        ((try simp only [Handle] at *); omega)
      · subst heq
        rw [hent] at he
        cases he
        ((try simp only [Handle] at *); omega)
      · have := hok.wf2.apart g e h ent he hent hgt
        ((try simp only [Handle] at *); omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD]
    exact hf.2 g e he hend

/-- **FLAG's model step** (op 18), from the ghost's: the slot `a` is a defined name, the byte is at most 255;
the step adds `(H[a], b)` to the flag list. -/
theorem flag_model {T : BiTabs} {x : Args T} {k : Nat} {c : LoopG T} (hinv : Inv x k c) (hkN : k < x.ws.length)
    (hop : (decStep (x.mws.getD k 0)).op = 18) :
    ∃ h, (c.hs.getD (decStep (x.mws.getD k 0)).a 0).toNat = h ∧ (c.r.st.decodeN h).isSome ∧
      (decStep (x.mws.getD k 0)).b ≤ 255 ∧
      stepHMkF2 x.bs c.r (decStep (x.mws.getD k 0)) =
        some { c.r with flags := (h, (decStep (x.mws.getD k 0)).b) :: c.r.flags } := by
  obtain ⟨g', hg, -⟩ := ghost_step hinv hkN
  generalize decStep (x.mws.getD k 0) = s at hg hop ⊢
  obtain ⟨op, dst, a, b⟩ := s
  simp only at hop
  subst hop
  unfold stepG at hg
  by_cases hd : cBIH ≤ dst
  · simp only [hd, ↓reduceIte] at hg; cases hg
  simp only [hd, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨n, hn, hg⟩ := hg
  by_cases hb : b ≤ 255
  · obtain ⟨h1, hh1, hd1, hs1⟩ := slotN_of_ghost hinv hn
    refine ⟨h1, hs1, by rw [hd1]; rfl, hb, ?_⟩
    unfold stepHMkF2
    simp only [hd, ↓reduceIte, hh1, hb, Option.bind_eq_bind, Option.bind_some]
  · simp only [hb, ↓reduceIte] at hg
    cases hg

variable [XHost]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem r_flag {k0 : Nat} (hk : XInfixAt code k0) {T : BiTabs} (x : Args T) (R : SepProp) (ra : Int64)
    (t : MachineData) (k : Nat) (c : LoopG T) : (cuts x R ra t).Region (Post x R ra t) (.arm .flag k c) := by
  xenter hk
  obtain ⟨⟨⟨hsp, hdf, hkept, h14, h15, hbx, h13, h12⟩, hkN, hop, hdst, hbp, hdi, hsi⟩, hinv, hacc, hal⟩ := hpre
  have hacc0 := hacc
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hstk⟩ := hacc
  simp only [LoopMem, StackCells, BiCells, HCells, RoCells, StoreCells2, stepsA, nstepsA, strlenA, strsA] at hmem ⊢
  rw [← h14, ← h15] at hA1; rw [← h14] at hA2 hA3
  have hhl : c.hs.length = 4096 := hinv.hrel.1
  simp only [rg] at hbp hdi hsi
  xstep 5
  rotate_right 1
  · rename_i hlt hlt2
    have ha20 : (decStep (x.mws.getD k 0)).a < 2 ^ 20 := by simp only [decStep]; omega
    have hb : s.regs.rdi.toBitVec.toNat < c.hs.length := by
      rw [hhl]
      simp only [BitVec.ult, BitVec.toNat_setWidth, decide_eq_true_eq] at hlt
      rw [Nat.mod_eq_of_lt (by omega)] at hlt
      simpa using hlt
    xstep 1
    have hi1 : s.regs.rdi.toBitVec.toNat < 2 ^ 62 := by omega
    rw [idx4_eq _ _ hi1, hdi]
    obtain ⟨h, ehs, hn, hb255, hstep⟩ := flag_model hinv hkN hop
    have ehv : (BitVec.setWidth 64 (c.hs.getD (decStep (x.mws.getD k 0)).a 0#32)).toNat = h := by
      rw [fl_setW64_toNat, fl_z32, ehs]
    have hlen := flag_name_len hinv.img hn
    have hax : (BitVec.setWidth 64 (c.hs.getD (decStep (x.mws.getD k 0)).a 0#32)).toNat < c.img.us.length := by
      rw [ehv]; omega
    have hax5 : (BitVec.setWidth 64 (c.hs.getD (decStep (x.mws.getD k 0)).a 0#32)).toNat + 5 < c.img.us.length := by
      rw [ehv]; omega
    have hAr : RdOK s.regs.r15.toBitVec (4 * c.img.us.length) := hA1.2.1
    have hWn : WrOK (s.regs.r15.toBitVec + BitVec.setWidth 64 (c.hs.getD (decStep (x.mws.getD k 0)).a 0#32) * 4#64 + 20#64) 4 := by
      have hcap := hinv.img.wf2.cap_le
      have hal := hinv.img.arena.len
      rw [show (20#64) = BitVec.ofNat 64 20 from rfl, unit_adr ehv]
      exact hA1.wr.at (by rw [hinv.flo]; omega) (by omega) (by omega)
    xrun hk
    rotate_left 2
    · have hv8 : BitVec.setWidth 8 s.regs.rsi.toBitVec = BitVec.ofNat 8 (decStep (x.mws.getD k 0)).b := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hsi]
      obtain ⟨g', hinv'⟩ := inv_succ hinv hkN hstep
        (img' := { c.img with us := (c.img.us.set (h + 5)
          (putU (c.img.us.getD (h + 5) 0#32) 0 .W8 (BitVec.ofNat 8 (decStep (x.mws.getD k 0)).b))) })
        (vi' := c.vi) (hs' := c.hs)
        (stoimg_set2 _ (Or.inr rfl) hinv.img hn) (T.flag hn hinv.img hinv.vok)
        (ConLecheX86.F2.Prove.F10.BiInit.Geom.set _ _ _) hinv.hrel
        (w2_flag hinv.img.wf2 hinv.w2 hn hlen (by omega) hinv.fl) (e2_set2 _ hinv.img.wf2 (Or.inr rfl) hn hinv.e2)
        (c3_set2 _ hinv.img.wf2 (Or.inr rfl) hn hinv.c3)
        (fl_cons (by omega) hinv.fl) (flag_pads hinv.img hn _ hinv.pads)
      xcut (.loop (k + 1) ⟨{ c.img with us := (c.img.us.set (h + 5)
          (putU (c.img.us.getD (h + 5) 0#32) 0 .W8 (BitVec.ofNat 8 (decStep (x.mws.getD k 0)).b))) }, c.vi, c.hs,
        { c.r with flags := (h, (decStep (x.mws.getD k 0)).b) :: c.r.flags }, g'⟩)
      · obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8⟩ := hacc0
        refine ⟨⟨hsp, hdf, hkept, h14, h15, hbx, h13, ?_⟩, hinv',
          ⟨StoreAcc2.of_geom' hB1 (ConLecheX86.F2.Prove.F10.BiInit.Geom.set _ _ _), hB2, hB3, hB4, hB5, hB6, hB7, hB8⟩, hal⟩
        show s.regs.r12.toBitVec + 1#64 = _
        rw [h12, ofNat_succ64]
      · rw [ehv, hv8] at hm
        simp only [LoopMem, StackCells, BiCells, HCells, RoCells, StoreCells2, stepsA, nstepsA, strlenA, strsA]
        xsep hm
      · omega
    all_goals (xend; exact bi_exh h14 h15 hdf hkept hm)
  all_goals (xrun hk; xend; exact bi_exh h14 h15 hdf hkept hm)

end ConLecheX86.F2.Prove.F10.BiInit
