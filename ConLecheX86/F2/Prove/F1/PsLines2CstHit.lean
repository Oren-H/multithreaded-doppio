import ConLecheX86.F2.Prove.F1.PsLines2CstCuts

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join win_sub adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Json (NumberText)
open ConLeche.Frontend (ExprRec)

open ConLecheX86.F2.Prove.F1.Masks (NTab Covers NamesOf lmask)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]
omit [XHost] in
/-- What a list's maker gives is a level list of a larger store. -/
theorem lvs_made {p : PState} {img : StoreImg2} {ids : IdImg} (hok : ConLecheX86.F2.Prove.F1.Apply.ImgOK p img ids) {us : List Nat}
    (hus : ∀ u ∈ us, u < p.levels.size) {l : Handle} {st1 : Store} (hm : p.st.internLsC2 (lvHs p us) = some (l, st1)) :
    Store.Ext p.st st1 ∧ ∃ lus, st1.decodeLs l = some lus := by
  have hall : ∀ h ∈ lvHs p us, (p.st.decodeL h).isSome := by
    intro h hh
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hh
    simp only [Array.getElem?_eq_getElem (hus u hu), Option.getD_some]
    exact hok.lvDec _ (Array.getElem_mem _)
  have hsome := ConLecheX86.Link.decodeLList_isSome p.st (lvHs p us)
  rw [List.all_eq_true.2 hall] at hsome
  obtain ⟨lus, hlus⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨-, hX1, hdls⟩ := ConLecheX86.Link.internLsC2_spec hok.st.wf hlus hm
  exact ⟨hX1, _, hdls⟩

/-- The step of a constant line, from its text. -/
theorem cst_step {room : Room} {x : LsArgs V (withTab W)} {j : Nat} {p : PState} {sN sU sI : List UInt8} {n : Nat} {us : List Nat}
    (hj : j < x.ls.length) (hsN : NumberText sN (n : Int)) (hsU : UsText sU us) (hsI : NumberText sI (p.exprs.size : Int))
    (h : x.ls[j] = cPre sN ++ sU ++ [0x5D] ++ kIe ++ sI ++ kEnd1) :
    ∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.const n us) := by
  intro _
  refine lineStep_expr ?_
  rw [h, show cPre sN ++ sU ++ [0x5D] ++ kIe ++ sI ++ kEnd1 = constLine sN sU sI by simp [constLine]]
  exact constLine_record hsN hsU hsI

set_option maxHeartbeats 4000000 in
theorem cr_hit {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (hgen : GenH lgMask room dc x R ra t j p q T) (J : Nat) (sN sU : List UInt8) (n : Nat) (us : List Nat) (l : Handle) (km : BitVec 32) :
    (ccuts room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.hit J sN sU n us l km) := by
  xenter hk
  obtain ⟨hI, hcov, wK, hsN, hn, hsU, hus, hint, hdx, h8, hsi, hcnt, hJ51⟩ := hpre
  have hI0 := hI
  obtain ⟨hL, hj, h10⟩ := hI
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  obtain ⟨d, d1, d2, hn3, hn9, hoff, hie, hfn, hsound⟩ := hpred.sound
  rw [hoff, sext_off hn3 hn9] at h10
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q { g0 with macc := km } s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W64
      (win x.L (off x.ls j + J)) :=
    rd_at (off x.ls j + J) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx
  have k0 : RdOK s.regs.rdx.toBitVec 8 := RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  have hA := own_adr (m := off x.ls j + J) (n := d) (o := 7) hdx h10 (by omega)
  have r1 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q { g0 with macc := km } s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 7#64) .W64
      (win x.L (off x.ls j + J + (7 + d - 8))) :=
    rd_at _ .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hA
  have k1 : RdOK (s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 7#64) 8 := RdOK.within hrL (by rw [hA, off_toNat (by omega)]; omega)
  have hB := own_adr (m := off x.ls j + J) (n := d) (o := 15) hdx h10 (by omega)
  have r2 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q { g0 with macc := km } s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 15#64) .W16
      (wordOfBytes .W16 ((x.L.drop (off x.ls j + J + (15 + d - 8))).take Width.W16.bytes)) :=
    rd_at _ .W16 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hB
  have k2 : RdOK (s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 15#64) 2 := RdOK.within hrL (by rw [hB, off_toNat (by omega)]; omega)
  simp only [LoopMem] at r0 r1 r2 ⊢
  xstep 3
  · exact exit_end fun m hm => hgen _ _ (CsIn.same hI0).1 hm
  rename_i c1
  xstep 2
  · exact exit_end fun m hm => hgen _ _ (CsIn.same hI0).1 hm
  rename_i c2
  xrun hk stops ["ps_lines__gen"]
  · exact exit_end fun m hm => hgen _ _ (CsIn.same hI0).1 hm
  rename_i c3
  obtain ⟨sI, hsI, hline, h32, hoff1⟩ := own_line wK hLA hj hn3 hn9 hie (hsound) (c1.trans hbp) c2
    (by rw [show off x.ls j + J + (7 + d) = off x.ls j + J + (15 + d - 8) by omega]; exact c3)
  obtain ⟨hX, hdec⟩ := lvs_made hok.1 hus hint
  have hl32 := ConLecheX86.F2.Prove.F1.PaConst.lt32_of_decodeLs2 hok.1.st (h := l) (by obtain ⟨lus, h⟩ := hdec; rw [h]; rfl)
  have hlen : ∀ hj : j < x.ls.length, (x.ls[j]).length + 1 = J + (7 + d + 2) := fun hj => by have := off_succ hj; omega
  have hJ17 : 17 ≤ J := by
    rw [← wK.len]; simp only [cPre, kConst, List.length_append, List.length_cons]; omega
  xcut (.mk { g0 with macc := km } n us l p.st q.img q.vi)
  · refine ⟨LoopCore.same (hL0.1.lg (LG' := fun _ => lgMask { p with st := p.st }) fun _ _ _ _ h => h) rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl, hcov, hj,
      ⟨cst_step hj hsN hsU hsI hline, h32, hn, hus, hint, hX, hdec, hl32, hok.1.st, hok.2.1, hacc.2.1, Grow2.refl _⟩, hpred.mid, ?_, ?_, hsi,
      ⟨hcnt, fun hj => by rw [hlen hj]; omega, fun _ => ⟨rfl, rfl, fun hj => by rw [hlen hj]; omega⟩⟩⟩
    · show s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 17#64 = _
      rw [own_adr (m := off x.ls j + J) (n := d) (o := 17) hdx h10 (by omega), hoff1]
      congr 2; omega
    · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec) = _
      rw [h8]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  · exact hm

end ConLecheX86.F2.Prove.F1.PsLines2
