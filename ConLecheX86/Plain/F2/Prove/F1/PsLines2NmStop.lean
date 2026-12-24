import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmScan
import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmCnt
import ConLecheX86.F2.Prove.Store.MakersVRC
import ConLecheX86.Prove.F1.PaBVar

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.Apply (any_absorb any_frame)
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in rd_sub)
open ConLecheX86.Prove.F1.PsStr (FastOk)
open ConLecheX86.Prove.F1.Canon
open ConLecheX86.Prove.F1.Swar (scan_pos)
open ConLeche.Json (NumberText)
open ConLeche.Frontend (NameRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

def EndN (R : SepProp) (t : MachineData) (T : MachineState → Prop) : Prop :=
  ∀ (a : Int64) (s : MachineData), GiveUpAt t a s → Satisfies (anyHeap ∗ R) s.dmem → Runs a s T

omit [XHost] in
/-- A part of the bytes that are lent. -/
theorem ro_part {a : BitVec 64} {L : List (BitVec 8)} {o n : Nat} (h : o + n ≤ L.length) :
    (a ↦ᵣ L) = (a ↦ᵣ L.take o) ∗ ((a + BitVec.ofNat 64 o) ↦ᵣ (L.drop o).take n) ∗ ((a + BitVec.ofNat 64 (o + n)) ↦ᵣ L.drop (o + n)) := by
  conv => lhs; rw [← List.take_append_drop o L, ← List.take_append_drop n (L.drop o)]
  rw [pointsToBytesRO_append, pointsToBytesRO_append]
  have e1 : (L.take o).length = o := by simp; lia
  have e2 : ((L.drop o).take n).length = n := by simp; lia
  rw [e1, e2, List.drop_drop, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem lineStep_name {room : Room} {p : PState} {l : List UInt8} {i : Nat} {r : NameRec}
    (h : ConLeche.Frontend.lineRecord l = some (.name i r)) : lineStep room p l = nameEntryMkF2 p i r := by
  simp only [lineStep, h]
  rfl

omit [XHost] in
/-- The three scratch words of the frame are not part of what is known. -/
theorem gNorm_scratch (g : Rd) (w : BitVec 32) (c : BitVec 64) (l : BitVec 32) :
    gNorm { g with w20 := w, cnt := c, last := l } = { gNorm g with w20 := w, cnt := c, last := l } := by
  unfold gNorm; split <;> rfl

theorem LoopCore.scratch {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopCore LG room dc x t k p q (gNorm g) s) (w : BitVec 32) (c : BitVec 64) (l : BitVec 32) :
    LoopCore LG room dc x t k p q (gNorm { g with w20 := w, cnt := c, last := l }) s := by
  rw [gNorm_scratch]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    ⟨h20.name, h20.pnam, h20.num, h20.nam, h20.lst, h20.lim, h20.bare⟩⟩

omit [XHost] in
/-- What the code takes from the counter. -/
theorem cnt_word (n : Nat) (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 4 + 6#64 = BitVec.ofNat 64 (n / 16 + 6) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h]
  rfl

set_option maxHeartbeats 4000000 in
theorem nr_stop {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T) (hendT : EndN R t T)
    (hin : ∀ y : String, (ConLecheX86.F2.Prove.Store.internStrVRC V y).Meets dc (Kraken.Labels.label! "st_intern_str"))
    (hmk : (ConLecheX86.F2.Prove.Store.mkNStrVRC V).Meets dc (Kraken.Labels.label! "st_mk_nstr"))
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI sP : List UInt8) (P m0 n : Nat) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.strEnd g r10 J sI sP P m0 n) := by
  xenter hk
  obtain ⟨hI, wK, hsP, hP, h8, hdi, hdx, hfast, ⟨hj0, hle⟩, hnl, hn8, B, hB⟩ := hpre
  have hI0 := hI
  obtain ⟨hL, hj, hsI, hN, h10, hcn⟩ := hI
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  have hLlt := hLA.2.2.2
  have hroom := in_bytes hLA hj hle (Nat.le_refl 64)
  obtain ⟨hbs, hsn⟩ := scan_pos hn8 hB
  obtain ⟨sS, y, g1, hlS, hstr, hsS, hutf⟩ := wK.fast hfast (by lia) hnl
  have hdxn : BitVec.ofNat 64 n + s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + (J + (m0 + n))) := by
    rw [BitVec.add_comm, adr hdx n]; congr 2; lia
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (BitVec.ofNat 64 n + s.regs.rdx.toBitVec) .W32
      (wordOfBytes .W32 ((x.L.drop (off x.ls j + (J + (m0 + n)))).take Width.W32.bytes)) :=
    rd_at (off x.ls j + (J + (m0 + n))) .W32 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; lia) hdxn
  have k0 : RdOK (BitVec.ofNat 64 n + s.regs.rdx.toBitVec) 4 := RdOK.within hrL (by rw [hdxn, off_toNat (by lia)]; lia)
  have hsz := hok.1.nm.size
  have hle' := hok.1.nm.le
  have hcap := hok.1.cap
  have hS := hacc.1.state
  rw [← h14] at hS
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have t1 : WrOK (s.regs.r14.toBitVec + 2424852#64) 4 := rdTab_wr hwT 2424852 4 (by decide) (by decide)
  clear hwT
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  simp only [LoopMem, PCells, IdCells, RdCells] at r0 ⊢
  rw [← h14] at r0 ⊢
  xstep 5
  rw [hsn]
  xstep 1
  generalize BitVec.ofNat 64 n + s.regs.rdx.toBitVec = E at hdxn r0 k0 ⊢
  xstep 2
  · exact exit_end fun m hm => hgen g _ (NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj
      (by simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14]; exact hm)
  · rename_i c1
    xstep 3
    · exact exit_end fun m hm => hgen g _ (NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj
        (by simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14]; exact hm)
    · rename_i c2
      xstep 9
      have hbytes : (x.L.drop (off x.ls j + J)).take (m0 + n) = (utf8Bytes y).map UInt8.toBitVec := by
        rw [hutf, hsS, ConLecheX86.Hand.Prove.F1.PsLinesPred2.map_toBitVec_bytesU]
      have hblen : ((utf8Bytes y).map UInt8.toBitVec).length = m0 + n := by
        rw [← hbytes, List.length_take, List.length_drop]; lia
      have hsi : E - s.regs.rdi.toBitVec = BitVec.ofNat 64 (m0 + n) := by
        rw [hdxn, hdi, ← Nat.add_assoc, ← BitVec.ofNat_add_ofNat]
        generalize BitVec.ofNat 64 (off x.ls j + J) = a; generalize BitVec.ofNat 64 (m0 + n) = b; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
      rw [ro_part (a := x.base) (o := off x.ls j + J) (n := m0 + n) (by lia), hbytes, ← hdi]
      generalize hL1 : x.L.take (off x.ls j + J) = L1
      generalize hL2 : x.L.drop (off x.ls j + J + (m0 + n)) = L2
      xcallHe (hin y) with (⟨p.st, (toW q).img, (toW q).vi⟩ : MkArgs2 V) (frame := F)
      case hd => lia
      case hmem =>
        simp only [ConLecheX86.F2.Prove.Store.internStrVRC, ConLecheX86.F2.Prove.Store.mkVRC2, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        rw [← h15]
        xent
      case hal => exact hal
      case hdf => exact hdf
      case hacc =>
        refine ⟨?_, ?_, ?_⟩
        · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img
          rw [h14, h15]; exact hacc.1
        · show V.acc s.regs.r14.toBitVec q.vi
          rw [h14]; exact hacc.2.1
        · show RdOK s.regs.rdi.toBitVec ((utf8Bytes y).map UInt8.toBitVec).length
          rw [hblen]
          exact RdOK.within hrL (by rw [hdi, off_toNat (by lia)]; lia)
      case hstk => exact stk_call2 hsp hstk0 hdc
      case hargs =>
        refine ⟨hok.1.st, hok.2.1, ?_⟩
        show (E - s.regs.rdi.toBitVec).toNat = _
        rw [hsi, hblen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      case hend =>
        intro ra' a' s' hends hm'
        refine Runs.done (Or.inl (hendT _ _ ⟨?_, hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
          Kept.trans' hkept hends.2.2.2.2.2⟩ ?_))
        · rw [hends.1]; exact Or.inr (Or.inr rfl)
        · repeat (replace hm' := any_absorb hm')
          exact hm'
      case hret =>
        intro s1 _
        refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st1 img1 vi1 hφ => ?_)
        obtain ⟨hmk1, hok1, hvok1, hva1, hgr1, -, -, hak1⟩ := hφ
        simp only [afterCall] at hmk1
        obtain ⟨-, hX1, hdecS⟩ := ConLecheX86.Link.internSC2_spec hok.1.st.wf hmk1
        have hcell := ConLecheX86.Prove.F1.Apply.MapOK.cell hok.1.nm P hP
        have hdecS' : (st1.decodeS s1.regs.rax.toBitVec.toNat).isSome := by rw [hdecS]; rfl
        have hs32 := ConLecheX86.F2.Prove.F1.Apply.lt32_of_decodeS hok1 hdecS'
        have hr1 : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat = s1.regs.rax.toBitVec.toNat := by
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hs32, Nat.mod_eq_of_lt (by lia)]
        have hr2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat = p.names[P] := by
          rw [h8, ← hcell]
          show _ = (nmAt q.ids P).toNat
          have := (nmAt q.ids P).isLt
          simp only [BitVec.toNat_setWidth]
          lia
        obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.1.nmDec _ (Array.getElem_mem hP))
        xrun hk
        xcallHe hmk with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F2)
        case hd => lia
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.mkNStrVRC, ConLecheX86.F2.Prove.Store.mkVRC2, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          xent
        case hal => exact hal
        case hdf => rfl
        case hacc =>
          refine ⟨?_, ?_, trivial⟩
          · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1
            rw [h14, h15]; exact StoreAcc2.of_grow hacc.1 hgr1
          · exact hva1
        case hstk => exact stk_call2 hsp hstk0 hdc
        case hargs =>
          refine ⟨hok1, hvok1, ?_, ?_⟩
          · show (st1.decodeN (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat).isSome
            rw [hr2, ConLecheX86.Link.decodeN_ext hX1 hnq]; rfl
          · show (st1.decodeS (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rax.toBitVec)).toNat).isSome
            rw [hr1]; exact hdecS'
        case hend =>
          intro ra' a' s' hends hm'
          refine Runs.done (Or.inl (hendT _ _ ⟨?_, hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
            Kept.trans' hkept hends.2.2.2.2.2⟩ ?_))
          · rw [hends.1]; exact Or.inr (Or.inr rfl)
          · repeat (replace hm' := any_absorb hm')
            exact hm'
        case hret =>
          intro s2 _
          refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st' img' vi' hφ => ?_)
          obtain ⟨hmk2, hok', hvok', hva', hgr2, -, -, hak2⟩ := hφ
          simp only [afterCall, callEntry, Reg64s.get64, Reg64s.set64] at hmk2
          rw [hr2, hr1] at hmk2
          obtain ⟨sx, hsx⟩ := Option.isSome_iff_exists.1 hdecS'
          obtain ⟨-, hX2, hdec⟩ := ConLecheX86.Link.mkNStr2_spec hok1.wf (ConLecheX86.Link.decodeN_ext hX1 hnq) hsx hmk2
          have hdec' : (st'.decodeN s2.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
          have hroom3 := g1.room hLA hj
          have w4 : Win (bytesU x.L) (off x.ls j + (J + (m0 + n))) (kStrEnd ++ [10]) :=
            win_cmp (w := .W32) (n := 4) (by lia) rfl rfl c1 (by decide)
          have g2 := g1.add (c := kStrEnd) (ConLecheX86.Prove.F1.PsLines.win_sub w4 0 kStrEnd (by decide) (by decide)) (by decide)
          obtain ⟨hline, hoff⟩ := g2.line hLA hj (ConLecheX86.Prove.F1.PsLines.win_sub w4 3 [10] (by decide) (by decide))
          have hrec : ConLeche.Frontend.lineRecord x.ls[j] = some (.name p.names.size (.str P y)) := by
            rw [hline]
            have := strLine_record hsI hsP hstr
            unfold strLine at this
            simpa only [kdPre, List.append_assoc] using this
          have c2' : (BitVec.ofNat 64 q.ids.nn).ult (BitVec.ofNat 64 q.ids.cap) = true := c2
          have hnc : q.ids.nn < q.ids.cap := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at c2'
            lia
          have hncap : p.names.size < 2 ^ 32 := by lia
          have hentry := ConLecheX86.F2.Prove.F1.Apply.nameEntryF2_str (p := p) (i := p.names.size) rfl hncap hP hmk1 hmk2
          have hie := gNorm_ie g
          have hcnt := cnt_str (L := m0 + n) hcn hLA hj hsI (by lia) hsP hP wK.len (by rw [hoff]; simp only [kStrEnd, List.length_cons, List.length_nil]; lia)
            hok.1.st (by rw [List.length_map] at hblen; exact hblen) hmk1 hmk2 hok' hak1 hak2
          xrun hk
          xcut (.made { g with w20 := BitVec.setWidth 32 s.regs.r8.toBitVec,
                               cnt := g.cnt - ((E - s.regs.rdi.toBitVec) >>> 4 + 6#64),
                               last := BitVec.setWidth 32 s.regs.r11.toBitVec } (.str P y) s2.regs.rax.toBitVec.toNat st' img' vi')
          · refine ⟨?_, hj, ?_, ?_, ?_, hnc, hN.next, ?_, rfl, ?_⟩
            · refine LoopCore.scratch ?_ _ _ _
              exact LoopCore.same hL0.1 rfl rfl rfl hdf.symm ⟨rfl, rfl, rfl, rfl⟩ rfl
            · have := hpred; rw [hie.1, hie.2.1, hie.2.2] at this; exact this
            · show E + 4#64 = _
              rw [hdxn, hoff, show (4#64) = BitVec.ofNat 64 4 from rfl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
              congr 2
            · intro h0
              obtain ⟨e1, e2⟩ := h11 h0
              refine ⟨e1, ?_⟩
              show BitVec.setWidth 32 s.regs.r11.toBitVec = _
              rw [e2]; exact BitVec.setWidth_setWidth_of_le _ (by decide)
            · exact ⟨fun _ => (lineStep_name hrec).trans hentry, hentry, hX1.trans hX2, hok', hvok', by rw [← h14]; exact hva', hdec', hgr1.trans hgr2⟩
            · rw [← cnt_word (m0 + n) (by lia), ← hsi] at hcnt; exact hcnt
          · simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14, ← h15]
            rw [ro_part (a := x.base) (o := off x.ls j + J) (n := m0 + n) (L := x.L) (by lia), hbytes, ← hdi, hL1, hL2]
            simp only [callEntry, Reg64s.get64, Reg64s.set64, toW, BitVec.ofNat_eq_ofNat] at hm ⊢
            xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
