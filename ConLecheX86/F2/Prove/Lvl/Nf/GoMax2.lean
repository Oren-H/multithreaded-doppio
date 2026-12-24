import ConLecheX86.F2.Prove.Lvl.Nf.GoMax1

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Level.Nf
open_if_ns ConLecheX86.F2.Prove.Store

namespace ConLecheX86.F2.Prove.Lvl.Nf

/-! ## Facts -/

/-- The look-up of `lvl_nf_have` is the function's. -/
theorem have_eq (σ : St) (l : Level) : σ.have l = (if l = .zero then some (σ.pool.length, σ.pool.length) else look σ.memo l).map fun r => σ.slice r.1 r.2 := by
  cases l with
  | zero => rw [ite_eq_left rfl]; simp only [St.have, Option.map_some, slice_nil]
  | _ => rw [ite_eq_right (by intro h; cases h)]; rfl

theorem have_in {σ : St} (h : Ok σ) {l : Level} {r : Nat × Nat} (hr : (if l = .zero then some (σ.pool.length, σ.pool.length) else look σ.memo l) = some r) : r.1 ≤ r.2 ∧ r.2 ≤ σ.pool.length := by
  split at hr
  · cases hr; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact h.memo _ (get_in hr)

theorem FrLen.words {f : Fr} (h : FrLen f) {n : Nat} {W' : List (BitVec 64)} (hw : SameBelow n f.W W') : FrLen { f with W := W' } := ⟨h.bits, h.tab, hw.1.trans h.W⟩

variable [XHost]

section
variable {k : Nat} (hk : XInfixAt Go.code k) (x : GoA) (d : Nat) (lo : BitVec 64) (R : SepProp) (ra : Int64) (t : MachineData)
include hk

set_option maxHeartbeats 8000000 in
theorem r_msecond (hside : sideC.Meets (Kraken.Labels.label! "lvl_nf_side")) (hhave : haveC.Meets (Kraken.Labels.label! "lvl_nf_have")) (hadd : addC.Meets (Kraken.Labels.label! "lvl_nf_add"))
    (f : Fr) (σ : St) (v : BitVec 32) (a c : Level) (acc : List Piece) (b : Nat) : Goal x d lo R ra t (.mSecond f σ v a c acc b) := by
  xenter hk
  obtain ⟨hE, hG, hv, hsz, hroom, hacc, hrun⟩ := hpre
  obtain ⟨b1, b2, b3⟩ := hE.bas
  obtain ⟨hrs, hws⟩ := hE.stk
  have hsa := hE.below
  have hsp := hG.sp
  have har := hE.ar
  have hrB := har.rd
  have h15 : s.regs.r15.toBitVec = x.B := (congrArg UInt64.toBitVec hG.r15).trans hE.r15
  have hbpF : s.regs.rbp.toBitVec = x.F := (congrArg UInt64.toBitVec hG.rbp).trans hE.rbp
  have hdf := hG.df
  have hL := hG.st.lens
  simp only [cutMem]
  unfold BM sndL FrM
  rw [← hsp] at hrs hws hsa b1 b3 ⊢
  xrun hk
  refine wpS_callP hside (⟨x.toAr, v.toNat, a, c⟩ : SideA) lo
    (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₃₂ v) ∗ memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗
      ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ At (x.F + 33096#64) (σ.pool.length + acc.length)) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 48 ∗ FrM x.F f ∗ R)
    ?_ hdf hsa (by show lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega) ⟨har, h15, wide32 v, hv⟩ ?_
  · show _ ⊢ _ ∗ (X86WP.Heap.pointsToWords32 x.B x.us ∗ _)
    unfold FrM
    xent
  rintro - s1 ⟨g12, g13, gp, gq⟩
  have gp' : x.st.decodeL s1.regs.rax.toBitVec.toNat = some (side a c).1 := gp
  have gq' : x.st.decodeL s1.regs.rdx.toBitVec.toNat = some (side a c).2 := gq
  have hp32 := decodeL_lt32 har.wf.toWF gp'
  have hq32 := decodeL_lt32 har.wf.toWF gq'
  show wpS _ _ _ _ (Satisfies (_ ∗ (X86WP.Heap.pointsToWords32 x.B x.us ∗ _)))
  unfold FrM
  simp only [afterP]
  xrun hk
  have r12' : s1.regs.r12.toBitVec = At (x.F + 33096#64) σ.pool.length := (congrArg UInt64.toBitVec g12).trans hG.r12
  have r13' : s1.regs.r13.toBitVec.toNat = b := (congrArg (fun r : UInt64 => r.toBitVec.toNat) g13).trans hG.r13
  have hlt := side_size a c
  have hlt2 := side_lt a c
  have hdq : x.st.decodeL (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat = some (side a c).2 := by rw [narrow_wide hq32]; exact gq'
  obtain ⟨hlen, htg⟩ := lv_tag har.wf har.ar hdq
  have hj : (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat < x.us.length := by omega
  have hst := hG.st
  have hok := hG.ok
  have hpl := hok.pool
  rw [← h15] at hrB
  refine wpS_callP hhave ({ toGetA := ⟨x.F, x.st, f.bits, f.tab, σ.memo, s1.regs.rax.toBitVec.toNat, (side a c).1⟩, B := x.B, us := x.us, p := σ.pool.length } : HaveA) lo
    (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s1.regs.rdx.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ At (x.F + 33096#64) (σ.pool.length + acc.length)) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 48 ∗ Limits x.F ∗ ((x.F + 288#64) ↦₃₂ f.left) ∗ ((x.F + 292#64) ↦₃₂ f.dep) ∗ ((x.F + 296#64) ↦₃₂ f.np) ∗ ((x.F + 33096#64) ↦₆₄* f.W) ∗ R)
    ?_ rfl hsa (by show lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega) ⟨⟨hE.fr, hbpF, narrow_wide hp32, har.wf, gp', hst.tab⟩, har, h15, r12'⟩ ?_
  · show _ ⊢ _ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F f.bits f.tab) ∗ _)
    xent
  rintro - s2 ⟨k12, k13, hfd⟩
  show wpS _ _ _ _ (Satisfies (_ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F f.bits f.tab) ∗ _)))
  have hfd' : Found x.F (if (side a c).1 = .zero then some (σ.pool.length, σ.pool.length) else look σ.memo (side a c).1) s2 := hfd
  have q12 : s2.regs.r12.toBitVec = At (x.F + 33096#64) σ.pool.length := (congrArg UInt64.toBitVec k12).trans r12'
  have q13 : s2.regs.r13.toBitVec.toNat = b := (congrArg (fun r : UInt64 => r.toBitVec.toNat) k13).trans r13'
  have hh := have_eq σ (side a c).1
  cases hlk : (if (side a c).1 = .zero then some (σ.pool.length, σ.pool.length) else look σ.memo (side a c).1) with
  | none =>
    rw [hlk] at hfd' hh
    have hax : s2.regs.rax.toBitVec = 0#64 := hfd'
    simp only [afterP]
    xrun hk
    xcut (.fail f)
    · exact ⟨hE, ⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hL, by rw [hrun, second_max, hh]; rfl⟩
    · simp only [cutMem]
      refine Satisfies.mono (BM_any (snd_any (bas t) (BitVec.setWidth 32 s1.regs.rdx.toBitVec) (At (x.F + 33096#64) (σ.pool.length + acc.length)))) ?_
      unfold BM sndL FrM
      rw [← hsp]
      xsep hm
    · show 0 < 40000 + sizeOf (Level.max a c); omega
  | some r =>
    rw [hlk] at hfd' hh
    have hin := have_in hok hlk
    have hh' : σ.have (side a c).1 = some (σ.slice r.1 r.2) := hh
    have hne0 : s2.regs.rax.toBitVec ≠ 0#64 := by rw [hfd'.1]; exact pool_ne hE.fr (Nat.le_trans hin.1 (Nat.le_trans hin.2 hpl))
    simp only [afterP]
    xrun hk
    refine wpS_callP hadd (⟨x.F, f.W, σ.pool.length, acc.length, r.1, r.2, none, b⟩ : AddA) lo
      (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s1.regs.rdx.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ At (x.F + 33096#64) (σ.pool.length + acc.length)) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 48 ∗ Tab x.F f.bits f.tab ∗ ((x.F + 288#64) ↦₃₂ f.left) ∗ ((x.F + 292#64) ↦₃₂ f.dep) ∗ ((x.F + 296#64) ↦₃₂ f.np) ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ R)
      ?_ rfl hsa (by show lo.toNat + 56 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega)
      ⟨hE.fr, hL.W, hbpF, q12, rfl, hfd'.1, hfd'.2, hbpF, hroom, hin.1, hin.2, fun i h => (by cases h), q13⟩ ?_
    · show _ ⊢ _ ∗ ((Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* f.W)) ∗ _)
      xent
    rintro W1 s3 ⟨m12, hsb, hans⟩
    show wpS _ _ _ _ (Satisfies (_ ∗ ((Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* W1)) ∗ _)))
    have p12 : s3.regs.r12.toBitVec = At (x.F + 33096#64) σ.pool.length := (congrArg UInt64.toBitVec m12).trans q12
    have hW1 := hL.words hsb
    have hst1 := hst.write hsb
    dsimp only [setPc] at hans
    rw [hacc, ← slice_pcs hst hin.1 hin.2] at hans
    cases ha : addL σ.pool.length (Piece.num 0) acc (σ.slice r.1 r.2) b with
    | none =>
      rw [ha] at hans
      have hax : s3.regs.rax.toBitVec = 0#64 := hans
      simp only [afterP]
      xrun hk
      xcut (.fail { f with W := W1 })
      · exact ⟨hE, ⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hW1, by rw [hrun, second_max, hh']; dsimp only; rw [ha]; rfl⟩
      · simp only [cutMem]
        refine Satisfies.mono (BM_any (snd_any (bas t) (BitVec.setWidth 32 s1.regs.rdx.toBitVec) (At (x.F + 33096#64) (σ.pool.length + acc.length)))) ?_
        unfold BM sndL FrM
        rw [← hsp]
        xsep hm
      · show 0 < 40000 + sizeOf (Level.max a c); omega
    | some q =>
      obtain ⟨M, bM⟩ := q
      rw [ha] at hans
      obtain ⟨hax, p13, hMl, hMp⟩ := (show s3.regs.rax.toBitVec = At (x.F + 33096#64) (σ.pool.length + M.length) ∧ s3.regs.r13.toBitVec.toNat = bM ∧ σ.pool.length + M.length < 5200 ∧
        pcs W1 σ.pool.length M.length = M from hans)
      obtain ⟨-, hbM, -, hMf⟩ := addL_ok ha (by rw [← hacc]; exact fit_pcs _ _ _) (hok.slice_fit _ _)
      have hne1 : s3.regs.rax.toBitVec ≠ 0#64 := by rw [hax]; exact pool_ne hE.fr (Nat.le_of_lt hMl)
      have hble := hG.ble
      rw [← h15]
      simp only [afterP]
      xrun hk
      ·
        rename_i h1
        rw [htg] at h1
        have hm2 := (tag_max _).mp h1
        obtain ⟨a', c', hac⟩ := isMax_eq hm2
        xcut (.mSecond { f with W := W1 } σ (BitVec.setWidth 32 s1.regs.rdx.toBitVec) a' c' M bM)
        · refine ⟨hE, ⟨⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hG.rbx, p12, p13, Nat.le_trans hbM hble, hst1, hok, hG.new⟩, ?_, by rw [← hac]; omega, Nat.le_of_lt hMl, hMp, ?_⟩
          · rw [narrow32 hq32, gq', hac]
          · rw [hrun, second_max, hh']
            dsimp only
            rw [ha]; dsimp only
            rw [ite_eq_left hm2, hac]
        · simp only [cutMem]
          unfold BM sndL FrM
          rw [← hsp, ← h15, ← hax]
          xsep hm
        · show 40000 + sizeOf (Level.max a' c') < 40000 + sizeOf (Level.max a c)
          rw [← hac]; omega
      ·
        rename_i h1
        rw [htg] at h1
        have hm2 : ¬ isMax (side a c).2 = true := fun h => by rw [(tag_max _).mpr h] at h1; exact absurd h1 (by decide)
        rw [h15]
        refine wpS_callP hhave ({ toGetA := ⟨x.F, x.st, f.bits, f.tab, σ.memo, (BitVec.setWidth 64 (BitVec.setWidth 32 s1.regs.rdx.toBitVec)).toNat, (side a c).2⟩, B := x.B, us := x.us, p := σ.pool.length } : HaveA) lo
          (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s1.regs.rdx.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ s3.regs.rax.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 48 ∗ Limits x.F ∗ ((x.F + 288#64) ↦₃₂ f.left) ∗ ((x.F + 292#64) ↦₃₂ f.dep) ∗ ((x.F + 296#64) ↦₃₂ f.np) ∗ ((x.F + 33096#64) ↦₆₄* W1) ∗ R)
          ?_ rfl hsa (by show lo.toNat + 0 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega) ⟨⟨hE.fr, hbpF, rfl, har.wf, hdq, hst.tab⟩, har, h15, p12⟩ ?_
        · show _ ⊢ _ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F f.bits f.tab) ∗ _)
          xent
        rintro - s4 ⟨k12, k13, hfd⟩
        show wpS _ _ _ _ (Satisfies (_ ∗ ((X86WP.Heap.pointsToWords32 x.B x.us ∗ Tab x.F f.bits f.tab) ∗ _)))
        have hfd' : Found x.F (if (side a c).2 = .zero then some (σ.pool.length, σ.pool.length) else look σ.memo (side a c).2) s4 := hfd
        have q12b : s4.regs.r12.toBitVec = At (x.F + 33096#64) σ.pool.length := (congrArg UInt64.toBitVec k12).trans p12
        have q13b : s4.regs.r13.toBitVec.toNat = bM := (congrArg (fun r : UInt64 => r.toBitVec.toNat) k13).trans p13
        have hhb := have_eq σ (side a c).2
        cases hlkb : (if (side a c).2 = .zero then some (σ.pool.length, σ.pool.length) else look σ.memo (side a c).2) with
        | none =>
          rw [hlkb] at hfd' hhb
          have hax0 : s4.regs.rax.toBitVec = 0#64 := hfd'
          simp only [afterP]
          xrun hk
          xcut (.fail { f with W := W1 })
          · exact ⟨hE, ⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hW1, by rw [hrun, second_max, hh']; dsimp only; rw [ha]; dsimp only; rw [ite_eq_right hm2, hhb]; rfl⟩
          · simp only [cutMem]
            refine Satisfies.mono (BM_any (snd_any (bas t) (BitVec.setWidth 32 s1.regs.rdx.toBitVec) (s3.regs.rax.toBitVec))) ?_
            unfold BM sndL FrM
            rw [← hsp]
            xsep hm
          · show 0 < 40000 + sizeOf (Level.max a c); omega
        | some r' =>
          rw [hlkb] at hfd' hhb
          have hinb := have_in hok hlkb
          have hhb' : σ.have (side a c).2 = some (σ.slice r'.1 r'.2) := hhb
          have hne2 : s4.regs.rax.toBitVec ≠ 0#64 := by rw [hfd'.1]; exact pool_ne hE.fr (Nat.le_trans hinb.1 (Nat.le_trans hinb.2 hpl))
          simp only [afterP]
          xrun hk
          refine wpS_callP hadd (⟨x.F, W1, σ.pool.length, M.length, r'.1, r'.2, none, bM⟩ : AddA) lo
            (F := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗ ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (s.regs.rsp.toBitVec ↦₃₂ BitVec.setWidth 32 s1.regs.rdx.toBitVec) ∗
      memRegion (s.regs.rsp.toBitVec + 4#64) 4 ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ s3.regs.rax.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec + 16#64) 48 ∗ Tab x.F f.bits f.tab ∗ ((x.F + 288#64) ↦₃₂ f.left) ∗ ((x.F + 292#64) ↦₃₂ f.dep) ∗ ((x.F + 296#64) ↦₃₂ f.np) ∗ X86WP.Heap.pointsToWords32 x.B x.us ∗ R)
            ?_ rfl hsa (by show lo.toNat + 56 + 8 ≤ s.regs.rsp.toBitVec.toNat; omega)
            ⟨hE.fr, hW1.W, hbpF, q12b, hax, hfd'.1, hfd'.2, hbpF, (Nat.le_of_lt hMl), hinb.1, hinb.2, fun i h => (by cases h), q13b⟩ ?_
          · show _ ⊢ _ ∗ ((Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* W1)) ∗ _)
            xent
          rintro W2 s5 ⟨n12, hsb2, hans2⟩
          show wpS _ _ _ _ (Satisfies (_ ∗ ((Limits x.F ∗ ((x.F + 33096#64) ↦₆₄* W2)) ∗ _)))
          have o12 : s5.regs.r12.toBitVec = At (x.F + 33096#64) σ.pool.length := (congrArg UInt64.toBitVec n12).trans q12b
          have hW2 := hW1.words hsb2
          have hst2 := hst1.write hsb2
          dsimp only [setPc] at hans2
          rw [hMp, ← slice_pcs hst1 hinb.1 hinb.2] at hans2
          cases hb2 : addL σ.pool.length (Piece.num 0) M (σ.slice r'.1 r'.2) bM with
          | none =>
            rw [hb2] at hans2
            have hax0 : s5.regs.rax.toBitVec = 0#64 := hans2
            simp only [afterP]
            xrun hk
            xcut (.fail { f with W := W2 })
            · exact ⟨hE, ⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hW2, by rw [hrun, second_max, hh']; dsimp only; rw [ha]; dsimp only; rw [ite_eq_right hm2, hhb']; dsimp only; rw [hb2]; rfl⟩
            · simp only [cutMem]
              refine Satisfies.mono (BM_any (snd_any (bas t) (BitVec.setWidth 32 s1.regs.rdx.toBitVec) (s3.regs.rax.toBitVec))) ?_
              unfold BM sndL FrM
              rw [← hsp]
              xsep hm
            · show 0 < 40000 + sizeOf (Level.max a c); omega
          | some q =>
            obtain ⟨M2, b2'⟩ := q
            rw [hb2] at hans2
            obtain ⟨hax2, o13, hM2l, hM2p⟩ := (show s5.regs.rax.toBitVec = At (x.F + 33096#64) (σ.pool.length + M2.length) ∧ s5.regs.r13.toBitVec.toNat = b2' ∧ σ.pool.length + M2.length < 5200 ∧
              pcs W2 σ.pool.length M2.length = M2 from hans2)
            obtain ⟨-, hbM2, -, hM2f⟩ := addL_ok hb2 hMf (hok.slice_fit _ _)
            have hne3 : s5.regs.rax.toBitVec ≠ 0#64 := by rw [hax2]; exact pool_ne hE.fr (Nat.le_of_lt hM2l)
            have hble2 := Nat.le_trans hbM2 (Nat.le_trans hbM hble)
            simp only [afterP]
            xrun hk
            xcut (.keep { f with W := W2 } { σ with pool := σ.pool ++ M2, b := b2' } (σ.pool.length, σ.pool.length + M2.length))
            · refine ⟨hE, ⟨⟨hsp, hG.rbp, hG.r15, hG.r14, rfl⟩, hG.rbx, ?_, o13, hble2, hst2.grow hM2p (Nat.le_of_lt hM2l) b2', Ok.grow hok hM2f (Nat.le_of_lt hM2l) hble2, hG.new⟩, Nat.le_add_right _ _, ?_, ⟨o12, hax2⟩, ?_⟩
              · show s5.regs.rax.toBitVec = At _ (σ.pool ++ M2).length
                rw [List.length_append]; exact hax2
              · show _ ≤ (σ.pool ++ M2).length
                rw [List.length_append]; exact Nat.le_refl _
              · rw [hrun, second_max, hh']
                dsimp only
                rw [ha]; dsimp only
                rw [ite_eq_right hm2, hhb']; dsimp only
                rw [hb2]; rfl
            · simp only [cutMem]
              refine Satisfies.mono (BM_any (snd_any (bas t) (BitVec.setWidth 32 s1.regs.rdx.toBitVec) s3.regs.rax.toBitVec)) ?_
              unfold BM sndL FrM
              rw [← hsp]
              xsep hm
            · show 5000 < 40000 + sizeOf (Level.max a c); omega
end

end ConLecheX86.F2.Prove.Lvl.Nf
