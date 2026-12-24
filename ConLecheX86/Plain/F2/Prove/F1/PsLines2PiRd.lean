import ConLecheX86.Plain.F2.Prove.F1.PsLines2PiIe

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem pt_ieread {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T)
    (b : Bool) (g' : Rd) (P : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.ieread b g' P bi v1 v3) := by
  obtain ⟨k', hk'⟩ := pi_ierd_at hk
  xenter hk
  obtain ⟨hF, hT, hv1, hv3, hsi, hdi, hdx, hw⟩ := hpre
  have hrm := hF.inb (c := 64) (by omega)
  have r0 := hF.rd (R := R) (ra := ra) (g' := g') s.regs.rsp.toBitVec 0 .W32 (by decide) hdx
  have k0 := hF.rdok 0 4 (by decide) hdx
  have hA3 : s.regs.rdx.toBitVec + 3#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + 3) := by
    rw [hdx, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have r1 := hF.rd (R := R) (ra := ra) (g' := g') s.regs.rsp.toBitVec 3 .W32 (by decide) hA3
  have k1 := hF.rdok 3 4 (by decide) hA3
  have hbk : ∀ (n : Nat), (¬ Win (bytesU x.L) (off x.ls j + P.length) kIe) →
      ((ptcuts LG room dc x tk R ra t j p q g).meas (.ieread b g' P bi v1 v3) s = n) →
      ∀ s' : MachineData, s'.regs = s.regs → s'.df = s.df → Satisfies (LoopMem dc x R ra t q g' s'.regs.rsp.toBitVec) s'.dmem →
      Runs (Kraken.Labels.label! "ps_plain__pi_ty_redo") s' ((ptcuts LG room dc x tk R ra t j p q g).Tgt (fun st => Runs st.pc st.data T) n) := by
    intro n hno hn s' hr hdf hm'
    rcases hw with h | ⟨P0, d, rfl, rfl, hN0, hw0, hnl0, hPl, h1, h8⟩
    · exact absurd h hno
    subst hn
    have hF0 : Ln LG room dc x t j p q g' P0 s' tk :=
      ⟨hF.regs.same (by rw [hr]) (by rw [hr]) (by rw [hr]) hdf ⟨rfl, rfl, rfl, rfl⟩ (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]),
        hF.lt, hw0, hnl0, by rw [hr]; exact hF.r10, hF.cnt⟩
    refine runs_cut (C := ptcuts LG room dc x tk R ra t j p q g') (.redo P0 bi v1 d) rfl ⟨⟨hF0, hN0, hv1, by rw [hr]; exact hsi⟩, h1, h8, ?_⟩ hm' (show 10 < 11 by decide)
    rw [hr, hdx, hPl, ← Nat.add_assoc]
  have hk7 := fun h => kIe_w (L := x.L) (o := off x.ls j + P.length) (by omega) h
  have hμ : 3 < (ptcuts LG room dc x tk R ra t j p q g).meas (.ieread b g' P bi v1 v3) s := by
    cases b
    · exact (by decide : 3 < 11)
    · exact (by decide : 3 < 4)
  have hPl : off x.ls j + (P ++ kIe).length = off x.ls j + P.length + 7 := by rw [List.length_append]; rfl
  xstep 5
  · rename_i hne
    refine exit_runs fun m hm => hbk _ (fun h => ?_) rfl _ rfl rfl hm
    rw [(hk7 h).1] at hne; exact absurd hne (by decide)
  · rename_i hne
    refine exit_runs fun m hm => hbk _ (fun h => ?_) rfl _ rfl rfl hm
    rw [(hk7 h).2] at hne; exact absurd hne (by decide)
  rename_i hc1 hc2
  have hF1 := hF.app (kIe_of (L := x.L) (o := off x.ls j + P.length) (by omega) hc1 hc2) (by decide)
  have H : ReadH (.of "pi_ierd") (fldA x j (P ++ kIe).length) (fun s' => Ln LG room dc x t j p q g' (P ++ kIe) s' tk ∧
      s'.regs.rsi.toBitVec = (exAt q.ids v1).setWidth 64 ∧ s'.regs.r8.toBitVec = (exAt q.ids v3).setWidth 64 ∧
      s'.regs.rdi.toBitVec = (fldA x j (P ++ kIe).length).p) (LoopMem dc x R ra t q g')
      ((ptcuts LG room dc x tk R ra t j p q g).Tgt (fun st => Runs st.pc st.data T)
        ((ptcuts LG room dc x tk R ra t j p q g).meas (.ieread b g' P bi v1 v3) s)) :=
    { fr := fun s1 s2 ⟨a1, a2, a3, a4⟩ hf => by
        have hf' := hf
        obtain ⟨-, -, -, f4, f5, f6, -⟩ := hf'
        exact ⟨a1.fr hf, by rw [f4]; exact a2, by rw [f6]; exact a3, by rw [f5]; exact a4⟩
      rd := fun r i w addr hi ha => rd_fld r i w hi ha
      ret := fun s h hN hm => runs_cut (C := ptcuts LG room dc x tk R ra t j p q g) (.ierdv g' P bi v1 v3) rfl
        ⟨h.1, hT, hv1, hv3, h.2.1, h.2.2.1, h.2.2.2, hN⟩ hm hμ
      gen := fun s h hm => Runs.done (Or.inl (hgen g' s h.1.regs hm)) }
  have hC := read_runs (.of "pi_ierd") [] hk' _ _ _ H (rr_eight _ hk' _ _ _ H)
  have hdi' : s.regs.rdx.toBitVec + 7#64 = (fldA x j (P ++ kIe).length).p := by
    show s.regs.rdx.toBitVec + BitVec.ofNat 64 7 = x.base + BitVec.ofNat 64 (off x.ls j + _)
    rw [hdx, hPl, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  xstep 2
  refine read_head (rest := []) (.of "pi_ierd") _ H hC ⟨hF1.same, hsi, ?_, hdi'⟩ hdi' hF1.fld.1 hF1.fld.2 ?_
  · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec) = _
    rw [hdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  intro s' hf hB hN
  xrun hk stops ["ps_plain__gen"]
  xcut (.ierdv g' P bi v1 v3)
  · exact ⟨hB.1.same, hT, hv1, hv3, hB.2.1, hB.2.2.1, hB.2.2.2, hN⟩
  · show SepProp.Satisfies (LoopMem dc x R ra t q g' s'.regs.rsp.toBitVec) m
    rw [hf.2.1]; exact hm
  · exact hμ

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
