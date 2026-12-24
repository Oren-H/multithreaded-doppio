import ConLecheX86.F2.Prove.F11.G4.Part144.MtCuts
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F11.Leaf.StructDoms
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Model
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F7.WhnfModel
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.Prove.F11.G4.Part144.MtRO

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove.F11.G4.Part144.MinorTy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.Part144 ConLecheX86.Prove.F11.G4.Part144.MinorTy

open ConLecheX86.Prove.F11.G4.P6
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G4 ConLecheX86.F2.Prove.F11.G4.P6
open_if_ns ConLecheX86.Prove.F11.G4.Part144.Mt

variable [XHost] (T : TierI)

/-- The tag byte of unit `r` (`(%r15,%r,4)`, a byte), its value and its access stated before the steps that read it. -/
theorem wpS_unit8 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {B r : BitVec 64} {us : List (BitVec 32)} (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat < us.length)
    (hw : RdOK B (4 * us.length))
    (k : MemRd (Satisfies P) (B + r * 4#64) .W8 (BitVec.setWidth 8 (us.getD r.toNat 0#32)) →
      RdOK (B + r * 4#64) 1 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := by
  refine k ?_ (RdOK.within hw (by
    have := B.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega))
  have h1 := MemRd.of_words32_ix_lowU (c := 0) (w := .W8) rfl (IxForm.intro B r 4 0) rfl rfl h (by decide) hi
  rwa [show B + r * BitVec.ofNat 64 4 + BitVec.ofNat 64 0 = B + r * 4#64 from BitVec.add_zero _] at h1

/-- Unit `r + i` (`4i(%r15,%r,4)`), its value and its access stated before the steps that read it. -/
theorem wpS_unit32 {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp}
    {B r : BitVec 64} {us : List (BitVec 32)} (i : Nat) (h : P ⊢ X86WP.Heap.pointsToWords32 B us ∗ F) (hi : r.toNat + i < us.length)
    (hw : RdOK B (4 * us.length))
    (k : MemRd (Satisfies P) (B + r * 4#64 + BitVec.ofNat 64 (4 * i)) .W32 (us.getD (r.toNat + i) 0#32) →
      RdOK (B + r * 4#64 + BitVec.ofNat 64 (4 * i)) 4 → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) :=
  k (MemRd.of_words32_ix (c := 4 * i) rfl (IxForm.intro B r 4 (4 * i)) (by omega) (by omega) h hi)
    (RdOK.within hw (by
      have := B.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega))

omit [XHost] in
/-- An existential of the memory at a jump, as a variable. -/
theorem exitS_ex {α : Sort _} {E : Int64 → MachineData → Prop} {l : Int64} {s : MachineData} {F : α → SepProp}
    (h : ∀ x, ExitS E l s (Satisfies (F x))) : ExitS E l s (Satisfies (∃∗ x, F x)) :=
  fun _ ⟨hp, ⟨x, hx⟩, hk⟩ => h x _ ⟨hp, hx, hk⟩

set_option maxHeartbeats 1000000 in
/-- **The first copy loop**: the binder of `fvs[j]` read from the class record and written into `all[j]`. -/
theorem r_cp1 {k : Nat} (hk : XInfixAt mtCodeF2 k) (nd : Nat)
    (hal : ibAllocC.Meets 0 (Kraken.Labels.label! "ib_alloc"))
    (htm : (ConLecheX86.F2.Prove.F11.G4.P1.tmajAtC T nd).Meets 0 (Kraken.Labels.label! "ib_tmaj_at"))
    (hop : (openPisIC T nd).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (hpd : (ConLecheX86.F2.Prove.F11.G4T.ACallees.piDomsC T nd).Meets 0 (Kraken.Labels.label! "ib_target_pi_doms_with"))
    (hih : (ConLecheX86.F2.Prove.F11.G4.P2.ihPartsIC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_ih_parts"))
    (han : (mkAppNK T nd).Meets 0 (Kraken.Labels.label! "mk_app_n"))
    (hmv : (ConLecheX86.F2.Prove.F11.G4.P1.motVarC T nd).Meets 0 (Kraken.Labels.label! "ib_gen_mot_var"))
    (hap : (mkAppK T.V nd).Meets 0 (Kraken.Labels.label! "st_mk_app"))
    (hbd : (ConLecheX86.F2.Prove.F11.G4.P1.bindC T).Meets 0 (Kraken.Labels.label! "ib_gen_binders"))
    (hct : (closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele"))
    (hsl : (spineLenK T nd).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hsf : (spineFillIC T nd).Meets 0 (Kraken.Labels.label! "spine_fill"))
    (hmc : (mkConstK T nd).Meets 0 (Kraken.Labels.label! "st_mk_const"))
    (a : IArgs T MtA) (R : SepProp) (ra : Int64) (t : MachineData) (g : GC T) (j : Nat) :
    (cuts2 T nd a R ra t).Region ((mtC T (nd + 64)).Outcome 0 a R ra t) (.cp1 g j) := by
  xenter hk
  obtain ⟨hregs, hjn, hrcx, hrax⟩ := hpre
  obtain ⟨hsp, hrbx, hr12, hrbp, hlrec, hihs, hfvs, hbs, hat, hlive, hcl, h14s, h15s, hdf, hkept, hS, hB,
    ⟨s0, hs0, hargs, hacc⟩, hal, hcd, hbseq, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, haddr, hallA⟩ := hregs
  rw [cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left, sepExists_sepConj_right,
    sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
    sepExists_sepConj_right]
  refine ConLecheX86.Prove.F11.G4.Part144.wpS_sepExists fun cw => ?_
  simp only [CctROw, sepConj_assoc, sepConj_pure_left_comm]
  refine ConLecheX86.Prove.F11.G4.Part144.wpS_pure fun hcct => ?_
  obtain ⟨hcok, hrd, hrdk⟩ := hcct
  rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩]
  match cw, hcok.len with
  | [w0, w1, w2], _ =>
    simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp]
    have hrdX : RdOK a.a.X 24 := hrd
    rw [← hr12] at hrd
    rw [← hr12, ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves]
    have hn : (BitVec.extractLsb' 32 32 w0).toNat = a.a.x.nF := by
      first
      | exact hcok.nf
      | simpa [BitVec.extractLsb', hi32] using hcok.nf
    have hlt := (BitVec.extractLsb' 32 32 w0).isLt
    obtain ⟨-, -, -, -, -, -, hneed, -⟩ := id hargs
    obtain ⟨-, -, -, harea⟩ := id hacc
    rw [hs0] at hneed harea
    have hneed' : a.lo.toNat + (144 + (nd + 64)) ≤ t.regs.rsp.toBitVec.toNat := hneed
    have hspN : s.regs.rsp.toBitVec.toNat + 136 = t.regs.rsp.toBitVec.toNat := by
      have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 136) % 2 ^ 64 := by
        rw [hsp, BitVec.toNat_add]; rfl
      have := s.regs.rsp.toBitVec.isLt
      omega
    obtain ⟨hsr, hsw⟩ := harea.guard (slack := 136) (by omega)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 136 = s.regs.rsp.toBitVec by
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := s.regs.rsp.toBitVec.isLt; omega] at hsr hsw
    bv_hiddenK (xstep 4)
    rotate_right 1
    all_goals try (show X86WP.ExitS _ _ _ _; xrunH hk)
    case _ =>
      unfold ConclSlots ConLecheX86.Prove.F11.G4.Part144.MinorTy.slotLo
      xnormt
      bv_hiddenK (xstep 1)
      rename_i hne
      have hne' : s.regs.rcx.toBitVec ≠ BitVec.setWidth 64 (BitVec.extractLsb' 32 32 w0) := by
        simpa using hne
      have hjlt : j < a.a.x.nF := by
        rcases Nat.lt_or_ge j a.a.x.nF with h | h
        · exact h
        · exact absurd (BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_setWidth, hrcx]; omega)) hne'
      have hrtf : a.rt.toNat ≤ g.fvsA.toNat :=
        Nat.le_trans (rt_le_tmTop T hat) haddr.fvs1
      have hfvsHi : g.fvsA.toNat + 4 * a.a.x.nF ≤ a.rl.toNat := by
        have h2 := haddr.fvs2
        have h3 := haddr.ws2
        have h4 := haddr.ihs2
        have h5 := hroom.le2
        rw [hfvs] at h2
        omega
      have hrdF : RdOK g.fvsA (4 * a.a.x.nF) := room_rd T hacc hrtf hfvsHi
      have h4j : s.regs.rcx.toBitVec * 4#64 = BitVec.ofNat 64 (4 * j) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]
        omega
      have hlu : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).length = a.a.x.nF := by
        rw [List.length_map]; exact hfvs
      simp only [RoomRecs, IbList]
      rw [WordList.words32_cell g.fvsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs) j (by omega), ← h4j]
      bv_hiddenK (xstep 1)
      all_goals bv_pruneK
      have hjf : j < g.fvs.length := by omega
      have hu : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32 = BitVec.ofNat 32 (g.fvs.getD j 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s, List.getElem?_map,
          List.getElem?_eq_getElem hjf]
        rfl
      have hlivej : LiveE g.σ.store (g.fvs.getD j 0) := by
        refine hlive.2.1 _ ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjf]
        exact List.getElem_mem hjf
      obtain ⟨-, ha3, hL, hcap, h32⟩ := ConLecheX86.F2.Prove.F11.Leaf.StructDoms.live_factsF hrep.1 hlivej
      have hB15 : s.regs.r15.toBitVec = a.B := by rw [h15s]; exact hB
      have hdxN : (BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32)).toNat = g.fvs.getD j 0 := by
        rw [hu]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt h32]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by decide) (by decide)))
      have h4x : BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32) * 4#64
          = BitVec.ofNat 64 (4 * g.fvs.getD j 0) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hdxN]
        omega
      have hrdA : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by
        rw [hB15]; exact hka.1.2.1
      have hcapN : (BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32)).toNat < g.x.img.us.length := by
        rw [hdxN]; exact hcap
      have hcapN2 : (BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32)).toNat + 2 < g.x.img.us.length := by
        rw [hdxN]; omega
      have hbj : g.bs.getD j 0 = Dread.fvarTyP g.σ.store (g.fvs.getD j 0) := by
        rw [hbseq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hjf]
        rfl
      have hjb : j < g.bs.length := by omega
      have hpl : (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.bs)).length = j := by
        rw [List.length_map, List.length_take]; omega
      have hsnoc : ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take (j + 1) g.bs)
          = ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.bs) ++ [BitVec.ofNat 32 (g.bs.getD j 0)] := by
        show List.map (BitVec.ofNat 32) (List.take (j + 1) g.bs)
          = List.map (BitVec.ofNat 32) (List.take j g.bs) ++ [BitVec.ofNat 32 (g.bs.getD j 0)]
        rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb,
          List.map_append]
        rfl
      have hset : ∀ (A : List (BitVec 32)) (vo x : BitVec 32) (n : Nat), n = A.length →
          (A ++ [vo]).set n x = A ++ [x] := by
        intro A vo x n hn
        subst hn
        simp
      have hfold : ∀ vo x : BitVec 32, x = BitVec.ofNat 32 (g.bs.getD j 0) →
          (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.bs) ++ [vo]).set s.regs.rcx.toBitVec.toNat x
            = ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take (j + 1) g.bs) := by
        intro vo x hx
        rw [hset _ vo x _ (by rw [hrcx, hpl]), hx, hsnoc]
      have hTy : Dread.fvarTyP g.σ.store (g.fvs.getD j 0)
          = ConLecheX86.Prove.F11.Leaf.StructDoms.fvarTy g.σ.store (g.fvs.getD j 0) := rfl
      have hval1 : ¬ BitVec.setWidth 8 (g.x.img.us.getD (g.fvs.getD j 0) 0#32) = 2#8 →
          (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32 = BitVec.ofNat 32 (g.bs.getD j 0) := fun hne => by
        rw [hu, hbj, hTy, ConLecheX86.F2.Prove.F11.Leaf.StructDoms.ty_of_tagne hrep.1.arena hlivej hne]
      have hval2 : BitVec.setWidth 8 (g.x.img.us.getD (g.fvs.getD j 0) 0#32) = 2#8 →
          g.x.img.us.getD ((BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32)).toNat + 3) 0#32
            = BitVec.ofNat 32 (g.bs.getD j 0) := fun h2 => by
        have h3 := ConLecheX86.F2.Prove.F11.Leaf.StructDoms.ty_of_tag2 hrep.1.wf2 hrep.1.arena hlivej h2
        rw [hdxN, hbj, hTy]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, ← h3, Nat.mod_eq_of_lt (BitVec.isLt _)]
      rw [ConLecheX86.F2.Prove.F11.Leaf.StructDoms.KCells_eqF, ← hB15]
      clear hu hTy hbj hsnoc hset
      refine wpS_unit8 (r := (BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32))) (us := g.x.img.us) (by xent) hcapN hrdA (fun _ _ => ?_)
      rcases ConLecheX86.F2.Prove.F11.Leaf.StructDoms.fvar_split hrep.1 hlivej with ⟨htag2, h4⟩ | htag2
      focus
        have hcapN3 : (BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32)).toNat + 3 < g.x.img.us.length := by
          rw [hdxN]; omega
        refine wpS_unit32 (r := (BitVec.setWidth 64 ((ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs).getD j 0#32))) (us := g.x.img.us) 3 (by xent) hcapN3 hrdA (fun _ _ => ?_)
        xrunH hk stops ["ib_class_minor_ty__cp1k"]
      rotate_right
      focus
        xstep 3
        all_goals first
          | (exfalso; rename_i hb; apply htag2; apply BitVec.eq_of_toNat_eq
             have hb' := hb
             try simp only [beq_iff_eq, Bool.not_eq_false] at hb'
             first
               | (have h8 := congrArg BitVec.toNat hb'
                  simp only [hdxN, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h8 ⊢
                  omega)
               | (simp only [hdxN, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hb' ⊢
                  omega))
          | skip
        skip
      all_goals first
        | (exfalso; rename_i hb
           have hb' := hb
           try simp only [beq_eq_false_iff_ne, ne_eq, Bool.not_eq_true, bne_iff_ne] at hb'
           apply hb'
           have h8 := congrArg BitVec.toNat htag2
           simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h8
           first
             | (apply BitVec.eq_of_toNat_eq
                simp only [hdxN, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                omega)
             | (simp only [hdxN, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                omega))
        | skip
      all_goals
        have hrtN := g.rt.isLt
        have haddr4 : (g.allA + s.regs.rcx.toBitVec * 4#64).toNat = g.allA.toNat + 4 * j := by
          rw [h4j, ConLecheX86.Prove.F11.G4.Part144.MinorTy.toNat_add_ofNat (by omega)]
        have hwrA : WrOK (s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := by
          rw [hrax]
          refine room_wr T hacc ?_ ?_
          · rw [haddr4]
            have h2 := haddr.fvs2
            have h3 := haddr.ws2
            have h4 := haddr.ihs2
            omega
          · rw [haddr4]
            have h5 := hroom.le2
            omega
        have hrdAll : RdOK (s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := RdOK.of_wr hwrA
        rw [← hrax, show s.regs.rax.toBitVec + s.regs.rcx.toBitVec * 4#64
              = s.regs.rax.toBitVec + BitVec.ofNat 64 (4 * (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.bs)).length) from by
            rw [hpl, h4j],
          ConLecheX86.Prove.F11.G4.Part144.MinorTy.cp_merge s.regs.rax.toBitVec (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.bs)) (4 * (a.a.x.nF + g.l) - 4 * j)
            (4 * (a.a.x.nF + g.l) - 4 * j - 4) _ (by omega) (by omega)]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine exitS_ex fun vold => ?_
        have hlen1 : s.regs.rcx.toBitVec.toNat < (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s (List.take j g.bs) ++ [vold]).length := by
          rw [List.length_append, hpl, hrcx]
          simp
        xrunH hk
      all_goals first
        | rw [hfold vold _ (hval2 htag2)]
        | rw [hfold vold _ (hval1 htag2)]
      all_goals
        have hrcx1 : (s.regs.rcx.toBitVec + 1#64).toNat = j + 1 := by
          rw [BitVec.toNat_add, hrcx, BitVec.toNat_ofNat]
          omega
        xcut (Cut.cp1 g (j + 1))
        · exact ⟨⟨hsp, hrbx, hr12, hrbp, hlrec, hihs, hfvs, hbs, hat, hlive, hcl, h14s, h15s, hdf,
            hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hcd, hbseq, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
            hroom, haddr, hallA⟩, by omega, hrcx1, hrax⟩
        · rw [hpl, ← h4j] at hm
          rw [show g.allA + BitVec.ofNat 64 (4 * (j + 1))
                = g.allA + BitVec.ofNat 64 (4 * j) + 4#64 from by
              rw [BitVec.add_assoc]
              congr 1
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega,
            show 4 * (a.a.x.nF + g.l) - 4 * (j + 1) = 4 * (a.a.x.nF + g.l) - 4 * j - 4 from by omega,
            cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left, sepExists_sepConj_right,
            sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
            sepExists_sepConj_right, ← hr12]
          refine Satisfies.mono (Entails.sepExists_intro [w0, w1, w2]) ?_
          simp only [CctROw]
          rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩, pointsToWords64RO_cons,
            pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
            ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves]
          unfold ConclSlots ConLecheX86.Prove.F11.G4.Part144.MinorTy.slotLo
          simp only [RoomRecs, IbList]
          rw [WordList.words32_cell g.fvsA (ConLecheX86.Prove.F11.G4.Part144.MinorTy.u32s g.fvs) j (by omega), ← h4j, ConLecheX86.F2.Prove.F11.Leaf.StructDoms.KCells_eqF,
            ← hB15, ← hrax]
          xnormt
          xsep hm
        · omega
    all_goals
      rename_i hend _af
      have hjeq : j = a.a.x.nF := by
        have h2 := congrArg BitVec.toNat hend
        rw [hrcx, BitVec.toNat_setWidth] at h2
        omega
      have h4n : s.regs.rcx.toBitVec * 4#64 = BitVec.ofNat 64 (4 * a.a.x.nF) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hrcx]
        omega
      xcut (Cut.cp2 g 0)
      · exact ⟨⟨hsp, hrbx, hr12, hrbp, hlrec, hihs, hfvs, hbs, hat, hlive, hcl, h14s, h15s, hdf,
          hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hcd, hbseq, hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
          hroom, haddr, hallA⟩, Nat.zero_le _, trivial, hrax, by rw [hrax, h4n]⟩
      · rw [hjeq] at hm
        rw [show g.bs.take a.a.x.nF = g.bs from List.take_of_length_le (Nat.le_of_eq hbs),
          show 4 * (a.a.x.nF + g.l) - 4 * a.a.x.nF = 4 * g.l from by omega] at hm
        simp only [List.take_zero, List.append_nil, Nat.sub_zero]
        rw [cctRO_eq, sepExists_sepConj_right, sepExists_sepConj_left, sepExists_sepConj_right,
          sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right,
          sepExists_sepConj_right, ← hr12]
        refine Satisfies.mono (Entails.sepExists_intro [w0, w1, w2]) ?_
        simp only [CctROw]
        rw [pure_sepConj_of_true ⟨hcok, hrd, hrdk⟩, pointsToWords64RO_cons,
          pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_nil, sepConj_emp,
          ConLecheX86.Prove.F11.G4.Part144.pointsTo64RO_halves]
        xnormt
        xsep hm
      · omega

end ConLecheX86.F2.Prove.F11.G4.Part144.MinorTy
