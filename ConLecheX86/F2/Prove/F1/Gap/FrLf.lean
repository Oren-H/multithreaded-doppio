import ConLecheX86.F2.Prove.F1.Gap.FrLend
import ConLecheX86.F2.Prove.F1.Gap.Tail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.Prove.F1.Lines hiding streamM linesM lineStep headStep linesM_nil linesM_cons streamM_nil streamM_cons
open ConLecheX86.F2.Prove.F1.Lines
open ConLecheX86.F2.Prove.F1.PsView ConLecheX86.F2.Prove.F1.FrViewC16
open ConLecheX86.Prove.F1.FrParseC16
open_if_ns ConLecheX86.F2.Prove.F1.FrParseC16
open ConLecheX86.F2.Prove.Twin

open ConLecheX86.Model.Renum
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells)
open ConLecheX86.Prove.F1.RenumLines (headStepR lineStepR linesR streamR streamR_cons linesR_append)

namespace ConLecheX86.F2.Prove.F1.Gap
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

theorem wpS_openLG {α β γ : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {A B O F : SepProp} {φ : α → β → γ → Prop} {C : α → β → γ → SepProp}
    (h : ∀ a b c, φ a b c → wpS p Q E s (Satisfies (A ∗ B ∗ (C a b c ∗ (O ∗ F))))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ ((O ∗ ∃∗ a, ∃∗ b, ∃∗ c, ⌜φ a b c⌝ ∗ C a b c) ∗ F))) := by
  rw [sepConj_assoc O, sepConj_left_comm O]
  exact wpS_open3 h

omit [XHost] in
theorem stream3G {room : Room} {x x1 x2 x3 : PState × RenMap} {hd : List UInt8} {rest tl : List (List UInt8)}
    (h1 : headStepR (applyLineMF2 room) x hd = .ok x1) (h2 : linesR (applyLineMF2 room) x1 rest = .ok x2) (h3 : linesR (applyLineMF2 room) x2 tl = .ok x3) :
    streamR (applyLineMF2 room) x ((hd :: rest) ++ tl) = .ok x3 := by
  rw [List.cons_append, streamR_cons, h1]
  simp only [linesR_append, h2, h3]

omit [XHost] in
theorem stream2G {room : Room} {x x1 x2 : PState × RenMap} {hd : List UInt8} {rest : List (List UInt8)}
    (h1 : headStepR (applyLineMF2 room) x hd = .ok x1) (h2 : linesR (applyLineMF2 room) x1 rest = .ok x2) :
    streamR (applyLineMF2 room) x (hd :: rest) = .ok x2 := by
  rw [streamR_cons, h1]
  simp only [h2]

omit [XHost] in
theorem headG {room : Room} {x x1 : PState × RenMap} {L : List (BitVec 8)} {hd : List UInt8} (hl : line L = hd)
    (h : stepG room true x (line L) = .ok x1) : headStepR (applyLineMF2 room) x hd = .ok x1 := by
  rw [← hl]; simpa [stepG] using h

/-- A give-up of a callee called at `s` (`r14`, `r15` there as at the entry `t`): `fr_parse`'s end. -/
theorem fr_end_fkG {room : Room} {dc : Nat} {x : FrArgsG V W} {R : SepProp} {ra : Int64} {t s st : MachineData}
    {a : Int64} (h14 : s.regs.r14 = t.regs.r14) (h15 : s.regs.r15 = t.regs.r15) (hkept : Kept t s)
    (hends : GiveUpAt s a st) (hm : st.dmem ⊨ anyHeap ∗ R) :
    (frParseG V W room).Outcome (dc + 48) x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨hends.1, hends.2.1.trans h14, hends.2.2.1.trans h15, hends.2.2.2.1, Kept.trans' hkept hends.2.2.2.2⟩, hm⟩

set_option maxHeartbeats 4000000 in
theorem r_lfG {k : Nat} (hk : XInfixAt ConLecheX86.Hand.Prove.F1.FrParse.code k) (room : Room) (dc : Nat) (hV : ∀ S vi, SepProp.NoRO (V.cells S vi))
    (hpg : (pgLineG V W room).Meets dc (Kraken.Labels.label! "pg_line")) (hps : (psLinesG V W room).Meets dc (Kraken.Labels.label! "ps_pick"))
    (x : FrArgsG V W) (R : SepProp) (ra : Int64) (t : MachineData) (qo : Nat) (T : List (BitVec 8)) (L : ListS) (e : Nat) :
    (fcuts room dc x R ra t).Region ((frParseG V W room).Outcome (dc + 48) x R ra t) (.lf qo T L e) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hbx, hbp, hn0, hnlt, hst, hrB, hr744, hrP, hrT, hwT, hrN, hacc, hstk, hdc⟩, hL, hsplit, hqo, h12, hcap, hdi, hTl, htk⟩ := hpre
  have hr744' : RdOK (s.regs.r14.toBitVec + 744#64) 8 := by rw [h14]; exact hr744
  have hTlt : T.length < 2 ^ 64 := by rw [hTl]; exact x.a.pb_lt
  have hrT' : RdOK x.a.tb T.length := by rw [hTl]; exact hrT
  have hok := hL.pok hst T
  have hacc' : PAccG V W s.regs.r15.toBitVec s.regs.r14.toBitVec x.a.q (k0 x T L) := hL.pacc (by rw [h14, h15]; exact hacc.1) hrB hrT' (by rw [h14]; exact hacc.2)
  have hlps := lend_ps hV hps x.a.base x.a.B x.a.tb T
  have hlpg := lend_pg hV hpg x.a.base x.a.B x.a.tb T
  intro m hm
  have hap : Apart x.a.base x.a.B x.a.tb T := by
    refine apart hnlt (F := ?far) (Satisfies.mono ?apa hm)
    case apa => simp only [FrMemG]; xent
  revert m
  intro m hm
  refine (?_ : wpS _ _ _ s (Satisfies _)) m hm
  have hline : ∀ {a : BitVec 64} {l : List (BitVec 8)}, InPiece x.a.base x.a.B x.a.tb T a l → LineIn (two x.a.base x.a.B x.a.tb T) a l := fun h => h.lineIn hnlt hTlt hap
  simp only [FrMemG, PCellsS, ListPart]
  rw [← h14, ← h15]
  xrun hk
  ·
    rename_i hne
    have hq0 : qo ≠ 0 := by
      rintro rfl; rw [h12, hbx] at hne; simp at hne
    have hqlt : qo + 64 ≤ x.a.B.length := by
      rcases hsplit with h | h
      · exact absurd h hq0
      · exact h.1
    obtain ⟨hd, rest, hml, hLA, hlineB, hLsA, hlen⟩ := main_lines hsplit (Nat.pos_of_ne_zero hq0) hnlt
    obtain ⟨hTLA, htlen⟩ := tail_lines (by lia) hTl hcap htk x.a.pb_lt
    have hj : hd.length + 1 ≤ x.a.B.length := by lia
    have p1 : InPiece x.a.base x.a.B x.a.tb T x.a.base x.a.B := .inl ⟨0, by lia, by simp, rfl⟩
    have p2 : InPiece x.a.base x.a.B x.a.tb T (x.a.base + BitVec.ofNat 64 (hd.length + 1)) (x.a.B.drop (hd.length + 1)) := .inl ⟨_, hj, rfl, rfl⟩
    have p3 : InPiece x.a.base x.a.B x.a.tb T x.a.tb T := .inr ⟨0, by lia, by simp, rfl⟩
    xcallHe hlpg with (⟨x.a.p, k0 x T L, x.a.q, x.a.base, x.a.B, true⟩ : PgArgsG V W) (frame := F1)
    case hd => lia
    case hmem =>
      simp only [lendC, lendQ_eq (k := k0 x T L) rfl p1, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine entails_trans (dup_fk (X := ?dupK1) ((ROPlain.pointsToBytesRO x.a.base x.a.B).sepConj W.roPlain) ?dupK1a ?dupK1b) ?dupK1c
      case dupK1a => xent
      case dupK1b => xent
      case dupK1c => xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs => exact ⟨hbx, rfl, hLA, hok, hline p1⟩
    case hacc => exact ⟨hrB, hacc'⟩
    case hstk => exact stk_fk hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (fr_end_fkG h14 h15 hkept hends ?_))
      fk_drop hm'
    case hret =>
      intro s1 hres1
      simp only [lendC, pgKeep, keepC]
      refine wpS_openLG (fun p1' k1 q1 hφ1 => ?_)
      obtain ⟨hst1, hok1, hacc1, hgr1, hkp1, hidk1, hkk1⟩ := hφ1
      have hres1' : s1.regs.rdx.toBitVec = x.a.base + BitVec.ofNat 64 ((line x.a.B).length + 1) := hres1
      xrun hk
      xcallHe hlps with (⟨p1', k1, q1, x.a.base + BitVec.ofNat 64 (hd.length + 1), rest, x.a.B.drop (hd.length + 1)⟩ : LsArgsG V W) (frame := F2)
      case hd => lia
      case hmem =>
        simp only [lendC, lendQ_eq hkk1.1 p2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine entails_trans (dup_fk (X := ?dupK2) ((ROPlain.pointsToBytesRO x.a.base x.a.B).sepConj ((ROPlain.pointsToBytesRO PfNat.nilAddr ConLecheX86.Prove.F1.PsView.nilBytes).sepConj W.roPlain)) ?dupK2a ?dupK2b) ?dupK2c
        case dupK2a => xent
        case dupK2b => xent
        case dupK2c => xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, ?_, hLsA, hok1, by rw [hkk1.1]; exact hline p2⟩
        · show s1.regs.rdx.toBitVec = _
          rw [hres1', hlineB]
        · show s.regs.r12.toBitVec = _
          rw [h12, ← hlen, ofNat_add3_fk]
      case hacc => exact ⟨by rw [List.length_drop]; exact hrB.sub _ _ (by lia), hrN, hacc1⟩
      case hstk => exact stk_fk hsp hstk
      case hend =>
        intro ra' a' s' hends hm'
        refine Runs.done (Or.inl (fr_end_fkG h14 h15 hkept hends ?_))
        fk_drop hm'
      case hret =>
        intro s2 _
        simp only [lendC, lsKeep, keepC]
        refine wpS_openLG (fun p2' k2 q2 hφ2 => ?_)
        obtain ⟨hst2, hok2, hacc2, hgr2, hkp2, hidk2, hkk2⟩ := hφ2
        have hkk2' := hkk1.trans hkk2
        xrun hk
        xcallHe hlps with (⟨p2', k2, q2, x.a.tb, splitLines (bytesU (x.a.B.drop qo)), T⟩ : LsArgsG V W) (frame := F3)
        case hd => lia
        case hmem =>
          simp only [lendC, lendQ_eq hkk2'.1 p3, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
          refine entails_trans (dup_fk (X := ?dupK3) ((ROPlain.pointsToBytesRO x.a.base x.a.B).sepConj ((ROPlain.pointsToBytesRO PfNat.nilAddr ConLecheX86.Prove.F1.PsView.nilBytes).sepConj W.roPlain)) ?dupK3a ?dupK3b) ?dupK3c
          case dupK3a => xent
          case dupK3b => xent
          case dupK3c => xent
        case hal => exact hal
        case hdf => rfl
        case hargs =>
          refine ⟨rfl, ?_, hTLA, hok2, by rw [hkk2'.1]; exact hline p3⟩
          show s.regs.rdi.toBitVec = _
          rw [hdi, htlen]
        case hacc => exact ⟨hrT', hrN, hacc2⟩
        case hstk => exact stk_fk hsp hstk
        case hend =>
          intro ra' a' s' hends hm'
          refine Runs.done (Or.inl (fr_end_fkG h14 h15 hkept hends ?_))
          fk_drop hm'
        case hret =>
          intro s3 _
          simp only [lendC, lsKeep, keepC]
          refine wpS_openLG (fun p3' k3 q3 hφ3 => ?_)
          obtain ⟨hst3, hok3, hacc3, hgr3, hkp3, hidk3, hkk3⟩ := hφ3
          obtain ⟨hc1, hc2, hc3⟩ := hL.close (hkk2'.trans hkk3) hok3 s.regs.r14.toBitVec
          xrun hk
          xcut (.done p3' k3.m k3.r q3 k3.g (k3.F.cN, k3.F.cL, k3.F.cE) (k3.F.ws ++ L.rest))
          · refine ⟨hsp, h14, h15, rfl, hkept, hstk, hdc, ?_, ⟨hok3.1, hok3.2.1, hok3.2.2.1⟩, ?_, Grow2.trans' hgr1 (Grow2.trans' hgr2 hgr3), W.keep_trans hkp1 (W.keep_trans hkp2 hkp3),
              ConLecheX86.Prove.Twin.IdKeepW.trans' hidk1 (ConLecheX86.Prove.Twin.IdKeepW.trans' hidk2 hidk3), hc1, hc2⟩
            · rw [lines_split hsplit, hml]
              exact stream3G (headG hlineB hst1) hst2 hst3
            · rw [← h14, ← h15]; exact hacc3.1
          · refine Satisfies.mono (FrMem_mono_fkG (TL := x.a.tb ↦ₛ T) (by rw [← hTl]; exact pointsToBytes_memRegion _ _)) ?_
            simp only [FrMemG, AreaPart, PCellsS]
            rw [← h14, ← h15]
            refine Satisfies.mono (frame_ent (F := ?dupKF) hc3 ?dupK4 ?dupK5) hm
            case dupK4 => xent
            case dupK5 => xent
  ·
    rename_i heq
    have hq0 : qo = 0 := by
      rw [h12, hbx] at heq; have := hnlt; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    subst hq0
    obtain ⟨hd, rest, hsl, hLAT, hlineT, hLsAT, hlenT⟩ := tail_head hn0 hTl (by lia) htk x.a.pb_lt
    have htkl : (tailOf x.a.B 0).length ≤ T.length := by
      have := congrArg List.length htk; simp only [List.length_take] at this; lia
    have hjT : hd.length + 1 ≤ T.length := by lia
    have p1 : InPiece x.a.base x.a.B x.a.tb T x.a.tb T := .inr ⟨0, by lia, by simp, rfl⟩
    have p2 : InPiece x.a.base x.a.B x.a.tb T (x.a.tb + BitVec.ofNat 64 (hd.length + 1)) (T.drop (hd.length + 1)) := .inr ⟨_, hjT, rfl, rfl⟩
    xcallHe hlpg with (⟨x.a.p, k0 x T L, x.a.q, x.a.tb, T, true⟩ : PgArgsG V W) (frame := G1)
    case hd => lia
    case hmem =>
      simp only [lendC, lendQ_eq (k := k0 x T L) rfl p1, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine entails_trans (dup_fk (X := ?dupJ1) ((ROPlain.pointsToBytesRO x.a.base x.a.B).sepConj W.roPlain) ?dupJ1a ?dupJ1b) ?dupJ1c
      case dupJ1a => xent
      case dupJ1b => xent
      case dupJ1c => xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs => exact ⟨rfl, rfl, hLAT, hok, hline p1⟩
    case hacc => exact ⟨hrT', hacc'⟩
    case hstk => exact stk_fk hsp hstk
    case hend =>
      intro ra' a' s' hends hm'
      refine Runs.done (Or.inl (fr_end_fkG h14 h15 hkept hends ?_))
      fk_drop hm'
    case hret =>
      intro s1 hres1
      simp only [lendC, pgKeep, keepC]
      refine wpS_openLG (fun p1' k1 q1 hφ1 => ?_)
      obtain ⟨hst1, hok1, hacc1, hgr1, hkp1, hidk1, hkk1⟩ := hφ1
      have hres1' : s1.regs.rdx.toBitVec = x.a.tb + BitVec.ofNat 64 ((line T).length + 1) := hres1
      xrun hk
      xcallHe hlps with (⟨p1', k1, q1, x.a.tb + BitVec.ofNat 64 (hd.length + 1), rest, T.drop (hd.length + 1)⟩ : LsArgsG V W) (frame := G2)
      case hd => lia
      case hmem =>
        simp only [lendC, lendQ_eq hkk1.1 p2, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
        refine entails_trans (dup_fk (X := ?dupJ2) ((ROPlain.pointsToBytesRO x.a.base x.a.B).sepConj ((ROPlain.pointsToBytesRO PfNat.nilAddr ConLecheX86.Prove.F1.PsView.nilBytes).sepConj W.roPlain)) ?dupJ2a ?dupJ2b) ?dupJ2c
        case dupJ2a => xent
        case dupJ2b => xent
        case dupJ2c => xent
      case hal => exact hal
      case hdf => rfl
      case hargs =>
        refine ⟨?_, ?_, hLsAT, hok1, by rw [hkk1.1]; exact hline p2⟩
        · show s1.regs.rdx.toBitVec = _
          rw [hres1', hlineT]
        · show s.regs.rdi.toBitVec = _
          rw [hdi, ← hlenT, ofNat_add3_fk]
      case hacc => exact ⟨by rw [List.length_drop]; exact hrT'.sub _ _ (by lia), hrN, hacc1⟩
      case hstk => exact stk_fk hsp hstk
      case hend =>
        intro ra' a' s' hends hm'
        refine Runs.done (Or.inl (fr_end_fkG h14 h15 hkept hends ?_))
        fk_drop hm'
      case hret =>
        intro s2 _
        simp only [lendC, lsKeep, keepC]
        refine wpS_openLG (fun p2' k2 q2 hφ2 => ?_)
        obtain ⟨hst2, hok2, hacc2, hgr2, hkp2, hidk2, hkk2⟩ := hφ2
        obtain ⟨hc1, hc2, hc3⟩ := hL.close (hkk1.trans hkk2) hok2 s.regs.r14.toBitVec
        xrun hk
        xnorm
        xcut (.done p2' k2.m k2.r q2 k2.g (k2.F.cN, k2.F.cL, k2.F.cE) (k2.F.ws ++ L.rest))
        · refine ⟨hsp, h14, h15, rfl, hkept, hstk, hdc, ?_, ⟨hok2.1, hok2.2.1, hok2.2.2.1⟩, ?_, Grow2.trans' hgr1 hgr2, W.keep_trans hkp1 hkp2, ConLecheX86.Prove.Twin.IdKeepW.trans' hidk1 hidk2, hc1, hc2⟩
          · rw [hsl]
            exact stream2G (headG hlineT hst1) hst2
          · rw [← h14, ← h15]; exact hacc2.1
        · refine Satisfies.mono (FrMem_mono_fkG (TL := x.a.tb ↦ₛ T) (by rw [← hTl]; exact pointsToBytes_memRegion _ _)) ?_
          simp only [FrMemG, AreaPart, PCellsS]
          rw [← h14, ← h15]
          refine Satisfies.mono (frame_ent (F := ?dupJF) hc3 ?dupJ4 ?dupJ5) hm
          case dupJ4 => xent
          case dupJ5 => xent

end ConLecheX86.F2.Prove.F1.Gap
