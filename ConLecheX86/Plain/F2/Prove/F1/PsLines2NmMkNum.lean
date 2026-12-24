import ConLecheX86.Plain.F2.Prove.F1.PsLines2NmStop
import ConLecheX86.F2.Prove.F1.ApplySteps2F104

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
open ConLeche.Json (NumberText)
open ConLeche.Frontend (NameRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem nr_pre_nn {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop) (room : Room)
    (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop} (hgen : GenN LG room dc x R ra t j p q T) (hendT : EndN R t T)
    (hmk : (ConLecheX86.F2.Prove.Store.mkNNumVRC V).Meets dc (Kraken.Labels.label! "st_mk_nnum"))
    (g : Rd) (r10 : BitVec 64) (J : Nat) (sI sP : List UInt8) (P : Nat) (z : List UInt8 × Nat) :
    (ncuts LG room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.pre (some z) g r10 J sI sP P) := by
  obtain ⟨sK, K⟩ := z
  xenter hk
  obtain ⟨hI, ⟨hsK, hK19, hsi⟩, wK, hsP, hP, hdx, h8⟩ := hpre
  have hI0 := hI
  obtain ⟨hL, hj, hsI, hN, h10, hcn⟩ := hI
  have hL0 := hL
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩, hbx, h11, hpred⟩ := hL
  have hLlt := hLA.2.2.2
  have hroom := wK.room hLA hj
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W16
      (wordOfBytes .W16 ((x.L.drop (off x.ls j + J)).take Width.W16.bytes)) :=
    rd_at (off x.ls j + J) .W16 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) hdx
  have k0 : RdOK s.regs.rdx.toBitVec 2 := RdOK.within hrL (by rw [hdx, off_toNat (by omega)]; omega)
  have r2 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) (s.regs.rdx.toBitVec + 2#64) .W8
      (wordOfBytes .W8 ((x.L.drop (off x.ls j + J + 2)).take Width.W8.bytes)) :=
    rd_at (off x.ls j + J + 2) .W8 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) (adr hdx 2)
  have k2 : RdOK (s.regs.rdx.toBitVec + 2#64) 1 := RdOK.within hrL (by rw [adr hdx 2, off_toNat (by omega)]; omega)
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
  simp only [LoopMem, PCells, IdCells, RdCells] at r0 r2 ⊢
  rw [← h14] at r0 r2 ⊢
  xstep 3
  · exact exit_end fun m hm => hgen g _ (NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj
      (by simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14]; exact hm)
  · rename_i c0
    xstep 2
    · exact exit_end fun m hm => hgen g _ (NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj
        (by simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14]; exact hm)
    · rename_i c1
      xstep 3
      · exact exit_end fun m hm => hgen g _ (NmIn.same hI0 rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl rfl).1 hj
          (by simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14]; exact hm)
      · rename_i c2
        have hcell := ConLecheX86.Prove.F1.Apply.MapOK.cell hok.1.nm P hP
        have hr2 : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat = p.names[P] := by
          rw [h8, ← hcell]
          show _ = (nmAt q.ids P).toNat
          have := (nmAt q.ids P).isLt
          simp only [BitVec.toNat_setWidth]
          omega
        have hr1 : s.regs.rsi.toBitVec.toNat = K := by rw [hsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.1.nmDec _ (Array.getElem_mem hP))
        xstep 4
        xcallHe hmk with (⟨p.st, (toW q).img, (toW q).vi⟩ : MkArgs2 V) (frame := F2)
        case hd => omega
        case hmem =>
          simp only [ConLecheX86.F2.Prove.Store.mkNNumVRC, ConLecheX86.F2.Prove.Store.mkVRC2, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          rw [← h15]
          xent
        case hal => exact hal
        case hdf => exact hdf
        case hacc =>
          refine ⟨?_, ?_, trivial⟩
          · show StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img
            rw [h14, h15]; exact hacc.1
          · show V.acc s.regs.r14.toBitVec q.vi
            rw [h14]; exact hacc.2.1
        case hstk => exact stk_call2 hsp hstk0 hdc
        case hargs =>
          refine ⟨hok.1.st, hok.2.1, ?_⟩
          show (p.st.decodeN (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r8.toBitVec)).toNat).isSome
          rw [hr2, hnq]; rfl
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
          obtain ⟨-, hX2, hdec⟩ := ConLecheX86.Link.mkNNum2_spec hok.1.st.wf hnq hmk2
          have hdec' : (st'.decodeN s2.regs.rax.toBitVec.toNat).isSome := by rw [hdec]; rfl
          have w4 : Win (bytesU x.L) (off x.ls j + J) kEnd2 := win_cmp (w := .W16) (n := 2) (by omega) rfl rfl c0 (by decide)
          have w5 : Win (bytesU x.L) (off x.ls j + J + 2) [10] := win_cmp (w := .W8) (n := 1) (by omega) rfl rfl c1 (by decide)
          have g2 := wK.add w4 (by decide)
          obtain ⟨hline, hoff⟩ := g2.line hLA hj w5
          have hrec : ConLeche.Frontend.lineRecord x.ls[j] = some (.name p.names.size (.num P K)) := by
            rw [hline]
            have := numLine_record hsI hsK hsP
            unfold numLine at this
            simpa only [kdPre, List.append_assoc] using this
          have c2' : (BitVec.ofNat 64 q.ids.nn).ult (BitVec.ofNat 64 q.ids.cap) = true := c2
          have hnc : q.ids.nn < q.ids.cap := by
            simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at c2'
            omega
          have hncap : p.names.size < 2 ^ 32 := by omega
          have hentry := ConLecheX86.F2.Prove.F1.Apply.nameEntryF2_num (p := p) (i := p.names.size) rfl hncap hP hmk2
          have hie := gNorm_ie g
          have hcnt := cnt_num hcn hLA hj hsI (by omega) hsP hP hsK hK19 wK.len (by rw [hoff, show kEnd2.length = 2 from rfl]; omega) hok.1.st hmk2 hok' hak2
          xrun hk
          xcut (.made { g with w20 := g.w20, cnt := g.cnt - 3#64, last := BitVec.setWidth 32 s.regs.r11.toBitVec } (.num P K)
            s2.regs.rax.toBitVec.toNat st' img' vi')
          · refine ⟨?_, hj, ?_, ?_, ?_, hnc, hN.next, ?_, rfl, ?_⟩
            · refine LoopCore.scratch ?_ _ _ _
              exact LoopCore.same hL0.1 rfl rfl rfl hdf.symm ⟨rfl, rfl, rfl, rfl⟩ rfl
            · have := hpred; rw [hie.1, hie.2.1, hie.2.2] at this; exact this
            · show s.regs.rdx.toBitVec + 3#64 = _
              rw [adr hdx 3, hoff]; congr 2
            · intro h0
              obtain ⟨e1, e2⟩ := h11 h0
              refine ⟨e1, ?_⟩
              show BitVec.setWidth 32 s.regs.r11.toBitVec = _
              rw [e2]; exact BitVec.setWidth_setWidth_of_le _ (by decide)
            · exact ⟨fun _ => (lineStep_name hrec).trans hentry, hentry, hX2, hok', hvok', by rw [← h14]; exact hva', hdec', hgr2⟩
            · exact hcnt
          · simp only [LoopMem, PCells, IdCells, RdCells]; rw [← h14, ← h15]
            simp only [toW] at hm ⊢
            xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
