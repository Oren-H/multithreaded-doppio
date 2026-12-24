import ConLecheX86.F2.Prove.F7.DomMatchLv.DomCall

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Link
open ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F5c (LPLists u32Of ULoc)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC goNeed goModel any_of dm_cut dm_bvar off_neg bvar_fits args_getElem args_size cut_test bin_bvar_of_tag fits_app fits_bvar)
open ConLecheX86.F2.Prove.F5.HLB (view_of_decodeE kids_of_decodeE)

namespace ConLecheX86.F2.Prove.F7.DomMatchLv

open Code

variable [XHost]

omit [XHost] in
/-- A closed node is cut at every cursor. -/
theorem cut_zero {st : Store} {h : Nat} (d : Nat) (hc : lbrCut st h 0 = true) : lbrCut st h d = true := by
  simp only [lbrCut, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
  exact ⟨hc.1, Nat.le_trans hc.2 (Nat.zero_le _)⟩

omit [XHost] in
/-- `cmpw %dx, 2(%r15,%rcx,4)`: the cursor is below the stored range iff the node is not cut there. -/
theorem cut16 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE} (hv : st.viewE? h = some v) (D : BitVec 64) (hd : D.toNat < satLbr) :
    (BitVec.setWidth 16 D).ult (BitVec.setWidth 16 (img.us.getD h 0#32 >>> 16)) = !(lbrCut st h D.toNat) := by
  rw [← cut_test hok hv D hd]
  have h1 : D.toNat % 2 ^ 16 = D.toNat := Nat.mod_eq_of_lt (Nat.lt_trans hd (by decide))
  have h2 : ((img.us.getD h 0#32 >>> 16).toNat % 2 ^ 16) % 2 ^ 32 % 2 ^ 64 = (img.us.getD h 0#32 >>> 16).toNat % 2 ^ 16 := by omega
  simp only [BitVec.ult, BitVec.toNat_setWidth, h1, h2]

omit [XHost] in
theorem hasLP_of {st : Store} {us : List (BitVec 32)} {h : Nat} (hb : us.getD h 0#32 &&& 512#32 = if st.hasLP h then 512#32 else 0#32) :
    ((us.getD h 0#32 &&& 512#32 == 0#32) = false → st.hasLP h = true) ∧ (us.getD h 0#32 &&& 512#32 = 0#32 → st.hasLP h = false) := by
  rw [hb]
  cases st.hasLP h
  · exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
  · exact ⟨fun _ => rfl, fun h => absurd h (by decide)⟩

set_option maxHeartbeats 4000000 in
/-- The argument of an application. -/
theorem rd_app {k : Nat} (hk : XInfixAt codeM k) (n : Nat) (x : LvA) (R : SepProp) (ra : Int64) (t : MachineData) (f a f' a' : Nat) :
    (dcuts n x R ra t).Region ((dmBelow n).Outcome 0 x R ra t) (.app f a f' a') := by
  obtain ⟨O, hO⟩ : ∃ O, O = (dmBelow n).Outcome 0 x R ra t := ⟨_, rfl⟩
  rw [← hO]
  xenter hk
  obtain ⟨hAt, ⟨hg, hlp⟩, hv, hvt⟩ := hpre
  have hAt0 := hAt
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hal, hok, hlim, hLs, ⟨⟨hrB, hrS, hrA, hsa⟩, hLa⟩, hstk, h10, h11⟩, ⟨p10, p11, htop, hde, hdt, hd, hcs⟩, hn, hmod, hft⟩ := hAt
  obtain ⟨hf, ha, -, hdA, -, ea⟩ := app_kids hok hv
  obtain ⟨-, -, -, hdA', -, ea'⟩ := app_kids hok hvt
  have hmdl : dmModel x s = (dmM x a s.regs.rdx.toBitVec.toNat a' && dmM x f s.regs.rdx.toBitVec.toNat f') := by
    simp only [dmModel, dmM]; rw [dl_app hlp hv hvt hf ha]
  have hfta := (fits_app hok.wf hde hv hft).2
  obtain ⟨w, hvw⟩ := view_of_decodeE hdA
  obtain ⟨hl3, ha32, htag, hbit, hfl⟩ := hdrE hok hvw
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < x.img.us.length := (hdrE hok hv).1
  have hk2 : s.regs.rsi.toBitVec.toNat + 2 < x.img.us.length := (hdrE hok hvt).1
  have hja : a < x.img.us.length := Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hl3
  have hcap : x.img.us.length ≤ 2 ^ 32 := by rw [hok.arena.len]; exact hok.wf2.cap_le
  have hja' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat < x.img.us.length := by rw [ea]; exact hja
  have hr8 : RdOK s.regs.rsp.toBitVec 8 := by have := hstk.1; simpa using this
  have hsv := hsaved
  obtain ⟨h_bx, h_bp, h12, h13, h14, h15⟩ := hsaved
  simp only [DMem, dmBelow, dmLvC, GoCells, MachineData.noMem]
  rw [← h14, ← h15]
  have hret : ∀ {st : MachineData}, st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64 → st.df = false → Kraken.X64.SysV.SavedRegs t st →
      st.regs.r10 = t.regs.r10 → st.regs.r11 = t.regs.r11 → st.regs.rax.toBitVec.toNat = (dmModel x s).toNat → st.dmem ⊨ DCells x R ra t s → O ⟨st, ra⟩ := by
    intro st a b c e f g i
    rw [hO]
    exact dm_ret a b c Kept.intro e f (by rw [hmod]; exact g) (dm_mem_ret hsp h14 h15 i)
  have hcutm : ∀ {s' : MachineData}, s'.regs.rsp = s.regs.rsp → s'.regs.rbx = s.regs.rbx → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 →
      s'.regs.r13 = s.regs.r13 → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → s'.regs.r10 = s.regs.r10 → s'.regs.r11 = s.regs.r11 →
      s'.regs.rdi = s.regs.rdi → s'.regs.rsi = s.regs.rsi → s'.regs.rdx = s.regs.rdx → DAt n x t s' := fun a b c d e f g h i j k l m =>
    DAt.same hAt0 a b c d e f g h i j k l m
  have hm9 : (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 8 < (s.regs.rdi.toBitVec.toNat + 1) * 2 ^ 80 + 9 := Nat.lt_succ_self _
  have F := fun (_ : Unit) => (⟨hasLP_of hbit, p10, htag, cut16 hok hvw s.regs.rdx.toBitVec hd⟩ : _ ∧ _ ∧ _ ∧ _)
  have G := fun (_ : Unit) => (⟨hd, hcs, hfl, hl3⟩ : _ ∧ _ ∧ _ ∧ _)
  clear hbit p10 htag hlim hal hsa hrS hLs hLa hstk hde hdt hd hcs hfl hl3
  xstep 4
  rw [ea]
  xstep 1
  ·
    xcut (.call f a f' a')
    · exact ⟨hcutm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp⟩, ⟨hv, hvt⟩, ea, ea'⟩
    · exact dm_mem h14 h15 hm
    · exact hm9
  · have hnp := (F ()).1.2 ‹_›
    have hgo : dmM x a s.regs.rdx.toBitVec.toNat a' = domMatchGo x.st x.args x.cs.length x.cs.length a s.regs.rdx.toBitVec.toNat a' := dl_noLP hnp
    xstep 1
    xstep 1
    ·
      have h := ‹(BitVec.setWidth 16 s.regs.rdx.toBitVec).ult _ = false›
      rw [ea, (F ()).2.2.2] at h
      have hc : lbrCut x.st a s.regs.rdx.toBitVec.toNat = true := by simpa using h
      xcut (.cut f a f' a')
      · refine ⟨hcutm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp⟩, ⟨hv, hvt⟩, by rw [ea]; exact ha32, ea', ?_⟩
        refine Eq.trans ?_ (hmdl.trans (by rw [hgo, dm_cut hc]; exact congrArg (fun q => (q == a' && dmM x f s.regs.rdx.toBitVec.toNat f')) ea.symm))
        rfl
      · exact dm_mem h14 h15 hm
      · exact hm9
    · have h := ‹(BitVec.setWidth 16 s.regs.rdx.toBitVec).ult _ = true›
      rw [ea, (F ()).2.2.2] at h
      have hc : lbrCut x.st a s.regs.rdx.toBitVec.toNat = false := by simpa using h
      clear h
      xstep 1
      xstep 1
      ·
        xcut (.call f a f' a')
        · exact ⟨hcutm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp⟩, ⟨hv, hvt⟩, ea, ea'⟩
        · exact dm_mem h14 h15 hm
        · exact hm9
      ·
        have h := ‹BitVec.setWidth 8 _ = 1#8›
        rw [ea] at h
        obtain ⟨i, rfl⟩ := bin_bvar_of_tag hok hvw h
        clear h
        obtain ⟨hd, hcs, hfl, -⟩ := G ()
        have h2v : a + 6 ≤ x.img.us.length := (live_facts2 hok hvw).2.2.2.1
        have hid : s.regs.rdx.toBitVec.toNat ≤ i := ConLecheX86.Link.not_cut_bvar hok.wf hvw hc hd
        have hi16 : i < 2 ^ 16 := bvar_fits hok hvw
        have hW : u64At x.img.us (a + 2) = BitVec.ofNat 64 i := hfl
        have hWn : (u64At x.img.us (a + 2)).toNat = i := by rw [hW, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hi16 (by decide))
        have hjN : (u64At x.img.us (a + 2) - s.regs.rdx.toBitVec).toNat = i - s.regs.rdx.toBitVec.toNat := by rw [BitVec.toNat_sub, hWn]; omega
        have hb3 : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 2 + 1 < x.img.us.length := by rw [ea]; omega
        have hb3' : (BitVec.setWidth 64 (x.img.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32)).toNat + 3 < x.img.us.length := hb3
        have hlen : x.cs.length < 2 ^ 62 := by have := x.top.isLt; omega
        have htopN : (x.top - BitVec.ofNat 64 (4 * x.cs.length)).toNat + 4 * x.cs.length = x.top.toNat := by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have hbxN : s.regs.r10.toBitVec.toNat = x.top.toNat := by rw [(F ()).2.1]
        have hargs : x.args.size = x.cs.length := args_size x.toGoA
        have hJB := fun (_ : Unit) => hW
        clear hW hfl
        obtain ⟨J, hJdef⟩ : ∃ J, i - s.regs.rdx.toBitVec.toNat = J := ⟨_, rfl⟩
        rw [hJdef] at hjN
        have hJk : J < x.cs.length := by rw [← hJdef]; exact fits_bvar hok.wf hvw hfta hid
        obtain ⟨P, hPdef⟩ : ∃ P, x.cs.length - 1 - J = P := ⟨_, rfl⟩
        have hPn : P < x.cs.length := by omega
        have hmemP : x.cs.getD P 0#32 ∈ x.cs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPn, Option.getD_some]; exact List.getElem_mem hPn
        have hrdiN : (BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat = (x.cs.getD P 0#32).toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (x.cs.getD P 0#32).isLt (by decide))]
        have hw32 : (x.cs.getD P 0#32).toNat < 2 ^ 32 := (x.cs.getD P 0#32).isLt
        have hcw : lbrCut x.st (x.cs.getD P 0#32).toNat s.regs.rdx.toBitVec.toNat = true := cut_zero s.regs.rdx.toBitVec.toNat (hfta.1 _ hmemP)
        have hN : (-(u64At x.img.us (a + 2) - s.regs.rdx.toBitVec)).toNat = (2 ^ 64 - J) % 2 ^ 64 := by rw [BitVec.toNat_neg, hjN]
        have hA : ∀ h', x.args[x.cs.length - 1 - (i - s.regs.rdx.toBitVec.toNat)]'h' = (x.cs.getD P 0#32).toNat := by
          intro h'; rw [← args_getElem (x := x.toGoA) hPn (by rw [hargs]; exact hPn)]; simp only [hJdef, hPdef]
        have hj3 : i - s.regs.rdx.toBitVec.toNat < x.cs.length ∧ i - s.regs.rdx.toBitVec.toNat < x.cs.length ∧ x.cs.length ≤ x.args.size :=
          ⟨by rw [hJdef]; exact hJk, by rw [hJdef]; exact hJk, by rw [hargs]; exact Nat.le_refl _⟩
        have hput : dmModel x s = ((BitVec.setWidth 64 (x.cs.getD P 0#32)).toNat == a' && dmM x f s.regs.rdx.toBitVec.toNat f') := by
          rw [hmdl, hgo, dm_bvar hc hvw, dite_eq_left hj3]
          simp only [hA]
          rw [ite_eq_left (by rw [hcw, Bool.or_true]), hrdiN]
        xstep 2
        rw [ea]
        xstep 2
        rw [(F ()).2.1, off_neg x.top _ hjN hJk htop, hPdef]
        clear hN
        xrun hk
        xcut (.cut f a f' a')
        · exact ⟨hcutm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ⟨hg, hlp⟩, ⟨hv, hvt⟩, by rw [hrdiN]; exact hw32, ea', hput⟩
        · exact dm_mem h14 h15 hm
        · exact hm9

end ConLecheX86.F2.Prove.F7.DomMatchLv
