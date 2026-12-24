import ConLecheX86.F2.Prove.F1.PsLines2CstCuts
import ConLecheX86.F2.Prove.Store.MakersVRC
import ConLecheX86.Prove.F1.PaBVar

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
open ConLecheX86.Prove.F1.Apply (any_absorb any_frame)

omit [XHost] in
/-- The table of level lists over a larger store. -/
theorem lgList_ext {p : PState} {st1 st2 : Store} {es : Array Handle} (h1 : st1.WF) (h2 : st2.WF) (hx : Store.Ext st1 st2) :
    ∀ t v n, lgList { p with st := st1 } t v n → lgList { p with st := st2, exprs := es } t v n := by
  rintro t v n ⟨d, us, l, a1, a2, a3, a4, a5, a6, a7⟩
  exact ⟨d, us, l, a1, a2, a3, a4, a5, a6, (h2.index _ _).mpr (hx.node? ((h1.index _ _).mp a7))⟩

omit [XHost] in
/-- The same with the masks. -/
theorem lgMask_ext {p : PState} {st1 st2 : Store} {es : Array Handle} (h1 : st1.WF) (h2 : st2.WF) (hx : Store.Ext st1 st2) :
    ∀ T t v n k, lgMask { p with st := st1 } T t v n k → lgMask { p with st := st2, exprs := es } T t v n k := by
  intro T t v n k h
  obtain ⟨w, hw⟩ := lgList_node (p := { p with st := st1 }) h1 h.1
  exact ⟨lgList_ext h1 h2 hx t v n h.1, h.2.ext h1 hx hw⟩

set_option maxHeartbeats 4000000 in
theorem cr_mk {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64)
    (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g0 : Rd) {T : MachineState → Prop}
    (hD : ∀ st img vi, V.ok st img vi → DeclWordOK2 st img.us)
    (hmc : (ConLecheX86.F2.Prove.Store.mkConstVRC V).Meets dc (Kraken.Labels.label! "st_mk_const"))
    (hmade : MadeC room dc x R ra t j p q T) (hendT : EndC R t T)
    (g : Rd) (n : Nat) (us : List Nat) (l : Handle) (st1 : Store) (img1 : StoreImg2) (vi1 : V.Img) :
    (ccuts room dc x R ra t j p q g0).Region (fun st => Runs st.pc st.data T) (.mk g n us l st1 img1 vi1) := by
  xenter hk
  obtain ⟨hC, hcov, hj, hcl, hmid, hbx, hdi, hsi, hcc⟩ := hpre
  have hC0 := hC
  obtain ⟨hsp, hal, h14, h15, hdf, hkept, hbp, hjl, hlm, hok, hacc, hgr, hkp, hid, hLA, hrL, hrN, hstk, hdc, hst⟩ := hC
  obtain ⟨lus, hlus⟩ := hcl.dec
  have hn := hcl.name
  have hnm := hok.1.nm.cell n hn
  obtain ⟨nq, hnq⟩ := Option.isSome_iff_exists.1 (hok.1.nmDec _ (Array.getElem_mem hn))
  have hnq1 := ConLecheX86.Link.decodeN_ext hcl.ext hnq
  have hdi' : s.regs.rdi.toBitVec.toNat = p.names[n] := by
    rw [hdi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (nmAt q.ids n).isLt; omega)]; exact hnm
  have hsa' : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec img1 := by rw [h14, h15]; exact StoreAcc2.of_grow hacc.1 hcl.grow
  have hva' : V.acc s.regs.r14.toBitVec vi1 := by rw [h14]; exact hcl.vacc
  simp only [LoopMem, PCells, toW]
  rw [← h14, ← h15]
  xstep 1
  xcallHe hmc with (⟨st1, img1, vi1⟩ : MkArgs2 V) (frame := F)
  case hd => omega
  case hmem =>
    simp only [ConLecheX86.F2.Prove.Store.mkConstVRC, ConLecheX86.F2.Prove.Store.mkVRC2, mkVC2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    xent
  case hal => exact hal
  case hdf => exact hdf
  case hacc => exact ⟨hsa', hva', trivial⟩
  case hstk => exact stk_call2 hsp hstk hdc
  case hargs =>
    refine ⟨hcl.img, hcl.vok, hD _ _ _ hcl.vok, ?_, ?_⟩
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [hdi', hnq1]; rfl
    · simp only [callEntry, Reg64s.get64, Reg64s.set64]
      rw [hsi, hlus]; rfl
  case hend =>
    intro ra' a' s' hends hm'
    refine Runs.done (Or.inl (hendT a' s' ⟨Or.inr (Or.inr hends.1), hends.2.2.1.trans h14, hends.2.2.2.1.trans h15, hends.2.2.2.2.1,
      Kept.trans' hkept hends.2.2.2.2.2⟩ ?_))
    iterate 12 replace hm' := any_absorb hm'
    exact hm'
  case hret =>
    intro s1 _
    refine ConLecheX86.Prove.F1.PaBVar.wpS_open3 (fun st2 img2 vi2 hφ => ?_)
    obtain ⟨hmk, hok2, hvok2, hva2, hgr2, -, -, hkeep⟩ := hφ
    simp only [callEntry, afterCall, Reg64s.get64, Reg64s.set64] at hmk
    rw [hdi', hsi] at hmk
    obtain ⟨-, hX2, hdec2⟩ := ConLecheX86.Link.mkConst2_spec hcl.img.wf hnq1 hlus hmk
    have hent := ConLecheX86.F2.Prove.F1.PaConst.exprEntryF2_const (i := p.exprs.size) rfl hcl.size hn hcl.lvs hcl.list hmk
    have hcnt' : CntOK x.ls (j + 1) img2.top img2.limit (img2.tapp.limit - img2.tapp.count) (q.ids.ne + 1) (min q.ids.cap q.ids.xl) (g.cnt - 3#64) :=
      CntOK.made (p := p) (p' := { p with st := st2, exprs := p.exprs.push s1.regs.rax.toBitVec.toNat }) (q' := { q with img := img2, vi := vi2 })
        hcc.cnt hLA hj (by have := hcc.low hj; omega) hok.1.st hok2 (fun h0 => by
          obtain ⟨e1, e2, h192⟩ := hcc.pos h0
          subst e1; subst e2
          have htop := intern2_top (show p.st.intern2 (.e (.const p.names[n] l)) = some (s1.regs.rax.toBitVec.toNat, st2) from hmk)
          have hu : (Node.e (.const p.names[n] l)).units = 8 := rfl
          exact ⟨h192 hj, by show st2.top ≤ _; omega, htop.2, hkeep.1, by
            show img2.tapp.count ≤ _; rw [hkeep.2]; exact Nat.le_add_right _ _⟩)
    xstep 1
    refine exit_end fun m hm => hmade g (.const n us) _ _ { q with img := img2, vi := vi2 } _
      (LoopCore.same (hC0.lg (LG' := fun _ T t v n k => p.exprs.size < q.ids.cap →
          lgMask { p with st := st2, exprs := p.exprs.push s1.regs.rax.toBitVec.toNat } T t v n k)
        (fun t v n k h _ => lgMask_ext hcl.img.wf hok2.wf hX2 _ t v n k h)) rfl rfl rfl hdf.symm ⟨rfl, rfl, rfl, rfl⟩ rfl)
      ⟨hj, hcl.step, fun _ => hent, rfl, rfl, rfl, hok2, hvok2, by rw [← h14]; exact hva2, by rw [hdec2]; rfl, rfl, rfl,
        ConLecheX86.F2.Prove.F1.Apply.grow_trans hcl.grow hgr2⟩
      (mcov_const hcl.img.wf (by rw [hnq1]; rfl) (by rw [hlus]; rfl) hmk hcov) hbx rfl hmid hcnt' ?_
    simp only [LoopMem, PCells, toW]
    rw [← h14, ← h15]
    xsep hm

end ConLecheX86.F2.Prove.F1.PsLines2
