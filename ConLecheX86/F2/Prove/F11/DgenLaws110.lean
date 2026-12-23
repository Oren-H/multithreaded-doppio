import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DgenModel
import ConLecheX86.F2.Prove.F11.DgenLive
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.DgenMadeR
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.DgenRMcCc
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.DmatchLvls
import ConLecheX86.F2.Prove.F11.DmatchSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetMajorNfs
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierBridge
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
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
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Model2.Copy2
import ConLecheX86.F2.Prove.F11.G2.Ctors
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.Dgen
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dgen

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## The precondition's parts -/

section In

variable {x : GenA}

theorem gl_in_rd (h : GenIn x) : GRd x.R x.R32 x.b x.E x.wR x.rd x.ms := h.2.1
theorem gl_in_wN (h : GenIn x) : x.wN = BitVec.ofNat 64 x.tbl.length := h.2.2.2.2.2.1
theorem gl_tbl_lt (h : GenIn x) : x.tbl.length < 2 ^ 32 := h.2.2.2.2.2.2.1
theorem gl_ncls_lt (h : GenIn x) : x.ms.length < 2 ^ 32 := h.2.2.2.2.2.2.2.1
theorem gl_npslots_lt (h : GenIn x) : x.p.nP + x.rd.slots.length < 2 ^ 32 := h.2.2.2.2.2.2.2.2.1
theorem gl_nslots_lt (h : GenIn x) : x.rd.slots.length < 2 ^ 32 := by have := gl_npslots_lt h; omega
theorem gl_npk_lt (h : GenIn x) : x.p.nP + x.p.k < 2 ^ 32 := h.2.2.2.2.2.2.2.2.2.1
theorem gl_in_tbl (h : GenIn x) : GTbl x.R x.R32 x.wT x.as x.tbl := h.2.2.2.1
theorem gl_ih_range (h : GenIn x) : G4T.ClassesCtors.IhRange x.rd x.ms.length := h.2.2.2.2.2.2.2.2.2.2.1

/-- The ntbl word (`r8` at the entry, `rcx` at [57]) as a count. -/
theorem gl_wN_toNat (h : GenIn x) : x.wN.toNat = x.tbl.length := by
  rw [gl_in_wN h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := gl_tbl_lt h; omega)

/-- **Every class's constructor count fits its u32 `TMAJ_NCTORS` field**. -/
theorem gl_ctors_lt (h : GenIn x) : ∀ M ∈ x.ms, M.ctors.length < 2 ^ 32 := by
  intro M hM
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hM
  obtain ⟨rw, -, -, -, -, -, -, hms⟩ := gl_in_rd h
  obtain ⟨tm, -, -, -, htm, -⟩ := hms c hc
  rw [← htm.nctors]
  exact (lo32 tm 7).isLt

/-- A sum of `n` numbers each below `2^32`, `n < 2^32`, is below `2^64`. -/
theorem gl_sum_lt : ∀ (l : List Nat), l.length < 2 ^ 32 → (∀ a ∈ l, a < 2 ^ 32) → l.sum < 2 ^ 64 := by
  intro l hl ha
  have key : ∀ (l : List Nat), (∀ a ∈ l, a < 2 ^ 32) → l.sum ≤ l.length * (2 ^ 32 - 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hb
      have h1 := hb a (List.mem_cons_self ..)
      have h2 := ih (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have h1 := key l ha
  have h2 : l.length * (2 ^ 32 - 1) < 2 ^ 64 := by
    have : l.length * (2 ^ 32 - 1) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  omega

/-- **Cut-table point 2**: the constructor sum the text compares at [87] (64 bits) is below `2^64`, so the
64-bit compare is the model's (`gm_ctors_sum`: the sum is this one, of the argument classes). -/
theorem gl_ctors_sum_lt (h : GenIn x) : (x.ms.map (·.ctors.length)).sum < 2 ^ 64 :=
  gl_sum_lt _ (by simpa using gl_ncls_lt h) (by
    intro a ha
    obtain ⟨M, hM, rfl⟩ := List.mem_map.mp ha
    exact gl_ctors_lt h M hM)

end In

/-! ## The SHAPE's member array -/

section Members

variable {R : RO} {b : Blk} {pa : BitVec 64} {p : BlockShape} {lv : Handle} {block : List CInfoH}
  {hdr mw cw rw : List (BitVec 64)}

/-- [46] reads `MS_TYPE` of every member: `MsTypes`. -/
theorem gl_mw_types (hs : GShape R b pa p lv block hdr mw cw rw) : MsTypes p mw :=
  ⟨hs.mlen, fun t ht => (hs.mem t ht).type⟩

/-- `MS_NAME` of every member: `MsNames`. -/
theorem gl_mw_names (hs : GShape R b pa p lv block hdr mw cw rw) : MsNames p mw := by
  refine ⟨hs.mlen, fun t ht => ?_⟩
  have ht' : t < p.members.length := ht
  have e : p.memberNames.getD t 0 = (p.members[t]).cvT.name := by
    simp [BlockShape.memberNames, List.getD_eq_getElem?_getD, ht']
  rw [e]
  exact (hs.mem t ht').name

end Members

/-! ## The formers' types the text writes at [47] -/

/-- formerTys: `MS_TYPE` of the members in order. -/
abbrev gl_fts (x : GenA) : List Handle := x.p.formers.map (·.type)

theorem gl_fts_length (x : GenA) : (gl_fts x).length = x.p.k := by
  simp [gl_fts, BlockShape.formers, BlockShape.k]

theorem gl_fts_live {x : GenA} {st : Store} (hl : GenLive st x) : ∀ h ∈ gl_fts x, LiveE st h := by
  intro h hm
  simp only [gl_fts, BlockShape.formers, List.map_map, List.mem_map, Function.comp] at hm
  obtain ⟨m, hm, rfl⟩ := hm
  exact ((hl.1.1 m hm).1.1).2

/-! ## `ib_classes_nfs` ([57]) -/

/-- **`ib_classes_nfs`' ghost** at the SHAPE's words `hdr`, `mw`, `RD_MS` = `msA`, formerTys at `f`. -/
def gl_nfsA (x : GenA) (hdr mw : List (BitVec 64)) (msA f : BitVec 64) (msw : List (List (BitVec 64))) :
    G4.P3.ClassesNfs.Args where
  mode := x.mode
  p := x.p
  lv := x.lv
  pA := x.pa
  hdr := hdr
  mw := mw
  ftA := f
  fts := gl_fts x
  rdA := x.wR
  msA := msA
  ms := x.ms
  tas := x.as
  tA := x.wT
  es := x.tbl
  msw := msw

variable [XHost]

/-- **`regsN`**: the registers of [57] and `genRecC`'s precondition (its store facts at the call's store `σ`,
`gm_GenLive_ext`) give `ib_classes_nfs`' register precondition. -/
theorem gl_nfs_regs (n : Nat) {x : GenA} {σ : RState} {t : MachineData} {hdr mw cw rw : List (BitVec 64)}
    {msA f : BitVec 64} {msw : List (List (BitVec 64))} (hin : GenIn x) (hl : GenLive σ.store x)
    (hs : GShape x.R x.b x.pa x.p x.lv x.block hdr mw cw rw) (hmsw : msw.length = x.ms.length)
    (h1 : t.regs.rdi.toBitVec = x.pa) (h2 : t.regs.rsi.toBitVec = f) (h3 : t.regs.rdx.toBitVec = x.wT)
    (h4 : t.regs.rcx.toBitVec = x.wN) (h5 : t.regs.r8.toBitVec = x.wR) :
    (G4.P3.ClassesNfs.sig n).regs σ (gl_nfsA x hdr mw msA f msw) t := by
  obtain ⟨-, -, -, -, hpl, -, ht, hms, -⟩ := id hl
  refine ⟨h1, h2, h3, ?_, h5, gl_ncls_lt hin, gl_tbl_lt hin, hmsw, hs.hlen, hs.k, hs.lvls, gl_mw_names hs,
    gl_fts_length x, hpl, gl_fts_live hl, fun M hM => ?_, fun e he => ?_⟩
  · show t.regs.rcx.toBitVec.toNat = x.tbl.length
    rw [h4, gl_wN_toNat hin]
  · obtain ⟨-, h2, -, h4, h5, -⟩ := hms M hM
    exact ⟨h2, h5, h4⟩
  · obtain ⟨-, h2, -, h4⟩ := ht e he
    exact ⟨h2, h4⟩

/-- A record of the chunks is readable. -/
theorem gl_inRO_rd {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (hacc : ROAcc R) :
    RdOK a (8 * rec.length) := by
  induction R with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hacc.1.sub (8 * o) (8 * rec.length) (by omega)
    · exact ih ⟨c', hc', o, rfl, hl, hr⟩ hacc.2

/-- **The RD's 32 bytes are readable** (`rd_rd`: its first 16; `RdOK a.a.rdA 8` of `r_mc`). -/
theorem gl_rd_rd {x : GenA} (hin : GenIn x) (hacc : ROAcc x.R) : RdOK x.wR 32 := by
  obtain ⟨rdw, hrw, hl, -⟩ := gl_in_rd hin
  have := gl_inRO_rd hrw hacc
  rwa [hl] at this

/-- **`xaccN`**: the two RD fields `ib_classes_nfs` reads (`RD_NCLS` at 4, `RD_MS` at 24) are readable. -/
theorem gl_nfs_acc (n : Nat) {x : GenA} (hin : GenIn x) (hacc : ROAcc x.R) (hdr mw : List (BitVec 64))
    (msA f : BitVec 64) (msw : List (List (BitVec 64))) :
    (G4.P3.ClassesNfs.sig n).xacc (gl_nfsA x hdr mw msA f msw) :=
  ⟨(gl_rd_rd hin hacc).sub 4 4 (by omega), (gl_rd_rd hin hacc).sub 24 8 (by omega)⟩

/-! ## `ib_classes_ctors` ([64]) -/

/-- The payload addresses of a SLOT array's words `sw` (`CSL_P`, word 2 of each slot). -/
def gl_Ps (sw : List (BitVec 64)) (n : Nat) : List (BitVec 64) := (List.range n).map fun j => sw.getD (3 * j + 2) 0#64

omit [XHost] in
/-- **The RD's slots fit their cells**, the payload addresses the SLOT array's `CSL_P` words. -/
theorem gl_rdFits {R : RO} {R32 : RO32} {SA : BitVec 64} {rd : ClassRead} (hsl : GSlots R R32 SA rd.slots)
    (hlt : rd.slots.length < 2 ^ 32) :
    ∃ sw, InRO R SA sw ∧ sw.length = 3 * rd.slots.length ∧ G4T.MinorSlot.RdFits rd (gl_Ps sw rd.slots.length) := by
  obtain ⟨sw, hin, hl, hj⟩ := hsl
  refine ⟨sw, hin, hl, by simp [gl_Ps], hlt, fun sl hm => ?_⟩
  obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hm
  exact (hj j hj').2.2.2.2.1

/-- **`ib_classes_ctors`' ghost** at the SHAPE's words `hdr`, `mw`, the SLOT array `SA`, recCls `RC`, the payload
addresses `Ps`, formerTys at `f`, MS' `v` at `A`. -/
def gl_ccA (x : GenA) (hdr mw : List (BitVec 64)) (SA RC : BitVec 64) (Ps : List (BitVec 64)) (f : BitVec 64)
    (v : List TargetMajor) (A : BitVec 64) : G4T.ClassesCtors.Cc where
  mode := x.mode
  p := x.p
  lv := x.lv
  pa := x.pa
  hdr := hdr
  mws := mw
  formerTys := gl_fts x
  ft := f
  rd := x.rd
  rda := x.wR
  ncls := x.ms.length
  SA := SA
  RC := RC
  Ps := Ps
  ms := v
  msa := A
  E := x.E

/-- **`regsC`**: the registers of [64], `genRecC`'s precondition (its store facts at the call's store `σ1`, the
store after `ib_classes_nfs`: `gm_GenLive_ext` with that call's `Ext`) and `classesNfs`' run give
`ib_classes_ctors`' register precondition. -/
theorem gl_cc_regs (n : Nat) {T : TierI} {x : GenA} {σ0 σ1 : RState} {t : MachineData}
    {hdr mw cw rw : List (BitVec 64)} {SA RC : BitVec 64} {Ps : List (BitVec 64)} {f A : BitVec 64}
    {v : List TargetMajor} {fe : EnvV} (hin : GenIn x) (hl : GenLive σ1.store x)
    (hs : GShape x.R x.b x.pa x.p x.lv x.block hdr mw cw rw) (hfits : G4T.MinorSlot.RdFits x.rd Ps)
    (hn : @classesNfsF2 RState T.I x.mode fe x.p (gl_fts x) x.tbl x.ms σ0 = .ok (v, σ1))
    (h1 : t.regs.rdi.toBitVec = x.pa) (h2 : t.regs.rsi.toBitVec = f) (h3 : t.regs.rdx.toBitVec = x.wR)
    (h4 : t.regs.rcx.toBitVec = A) (h5 : t.regs.r8.toBitVec.toNat = x.ms.length) :
    (G4T.ClassesCtors.ccSig n).regs σ1 (gl_ccA x hdr mw SA RC Ps f v A) t := by
  have hv : v.length = x.ms.length := gm_nfs_length hn
  have hcls := gm_cls_TmLiveG hn hl.2.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.1
  refine ⟨h1, h2, h3, h4, ?_, ?_, hs.hlen, hs.k, hs.np, hs.lvls, gl_mw_names hs, gl_npk_lt hin,
    gl_fts_length x, hfits, ?_, fun M hM => ?_, gl_fts_live hl, hl.2.2.2.2.1⟩
  · show t.regs.r8.toBitVec.toNat = v.length
    rw [h5, hv]
  · show v.length < 2 ^ 32
    rw [hv]; exact gl_ncls_lt hin
  · show G4T.ClassesCtors.IhRange x.rd v.length
    rw [hv]; exact gl_ih_range hin
  · obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := hcls M hM
    exact ⟨fun c hc => (h6 c hc).1.2, fun e he => (h7 e he).2.2.1, h2, h5, h4, h1⟩

/-! ## The lent cells (`xcells` = `ROCells R ∗ b.cells`): `xc_mw`, `xc_rd`, r_mc's `xcells` -/

omit [XHost] in
theorem gl_ro_eq {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    ROCells R = (ROCells R ∗ (a ↦₆₄ᵣ* rec)) :=
  SepProp.Entails.antisymm (ro_take h) (ro_give h)

omit [XHost] in
/-- The chunks beside `C` are a copy of a record and themselves beside `C`. -/
theorem gl_xc_take {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (C : SepProp) :
    (ROCells R ∗ C) = ((a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ C)) := by
  calc (ROCells R ∗ C) = ((ROCells R ∗ (a ↦₆₄ᵣ* rec)) ∗ C) := by rw [← gl_ro_eq h]
    _ = ((a ↦₆₄ᵣ* rec) ∗ (ROCells R ∗ C)) := by rw [sepConj_assoc]; exact sepConj_left_comm _ _ _

theorem gl_xc_rec (nd : Nat) {x : GenA} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO x.R a rec) :
    (genSig nd).xcells x = ((a ↦₆₄ᵣ* rec) ∗ (genSig nd).xcells x) :=
  gl_xc_take h (ROCells32 x.R32 ∗ x.b.cells)

omit [XHost] in
/-- A read-only 64-bit cell is its two read-only 32-bit halves (the twin of `pointsTo64_halves`). -/
theorem gl_ro64_halves (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ v.extractLsb' 0 32) ∗ ((a + 4#64) ↦₃₂ᵣ v.extractLsb' 32 32)) := by
  rw [pointsTo64RO_eq, pointsTo32RO_eq, pointsTo32RO_eq]
  have e := pointsToBytesRO_append a
    [(v.extractLsb' 0 32).extractLsb' 0 8, (v.extractLsb' 0 32).extractLsb' 8 8,
      (v.extractLsb' 0 32).extractLsb' 16 8, (v.extractLsb' 0 32).extractLsb' 24 8]
    [(v.extractLsb' 32 32).extractLsb' 0 8, (v.extractLsb' 32 32).extractLsb' 8 8,
      (v.extractLsb' 32 32).extractLsb' 16 8, (v.extractLsb' 32 32).extractLsb' 24 8]
  simp only [List.length_cons, List.length_nil, List.cons_append, List.nil_append] at e
  rw [show a + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = a + 4#64 by rfl] at e
  rw [← e]
  congr 1
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

omit [XHost] in
theorem gl_lo_ext (v : BitVec 64) : v.extractLsb' 0 32 = BitVec.setWidth 32 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, Nat.shiftRight_zero]

omit [XHost] in
theorem gl_hi_ext (v : BitVec 64) : v.extractLsb' 32 32 = BitVec.setWidth 32 (v >>> 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

omit [XHost] in
/-- A read-only 64-bit cell is its low and high u32 halves (`lo32`, `hi32` of the word). -/
theorem gl_ro64_lohi (a v : BitVec 64) :
    (a ↦₆₄ᵣ v) = ((a ↦₃₂ᵣ BitVec.setWidth 32 v) ∗ ((a + 4#64) ↦₃₂ᵣ BitVec.setWidth 32 (v >>> 32))) := by
  rw [gl_ro64_halves, gl_lo_ext, gl_hi_ext]

omit [XHost] in
theorem gl_bv32_of_toNat {w : BitVec 32} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h]
  exact (Nat.mod_eq_of_lt w.isLt).symm

omit [XHost] in
/-- A 4-word record is its four cells. -/
theorem gl_words4 (o : BitVec 64) (rw : List (BitVec 64)) (hl : rw.length = 4) :
    (o ↦₆₄ᵣ* rw) = ((o ↦₆₄ᵣ rw.getD 0 0#64) ∗ ((o + 8#64) ↦₆₄ᵣ rw.getD 1 0#64) ∗
      ((o + 16#64) ↦₆₄ᵣ rw.getD 2 0#64) ∗ ((o + 24#64) ↦₆₄ᵣ rw.getD 3 0#64)) := by
  obtain ⟨w0, w1, w2, w3, rfl⟩ : ∃ a b c d, rw = [a, b, c, d] := by
    rcases rw with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
    · simp only [List.length_nil] at hl; omega
    · simp only [List.length_nil, List.length_cons] at hl; omega
    · simp only [List.length_nil, List.length_cons] at hl; omega
    · simp only [List.length_nil, List.length_cons] at hl; omega
    · exact ⟨a, b, c, d, rfl⟩
    · simp only [List.length_cons] at hl; omega
  have e16 : o + 8#64 + 8#64 = o + 16#64 := by rw [BitVec.add_assoc]; rfl
  have e24 : o + 16#64 + 8#64 = o + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons,
    pointsToWords64RO_nil, sepConj_emp, e16, e24]
  rfl

/-- **`xc_rd`**: the lent cells hold RD's `RD_NSLOTS` (0), `RD_NCLS` (4), `RD_SLOTS` (8) cells of GRd's record
`rw` at `wR`, beside `RD_RECCLS`, `RD_MS` and themselves (`X1`). -/
theorem gl_xc_rd (nd : Nat) {x : GenA} {rw : List (BitVec 64)} (hin : InRO x.R x.wR rw) (hl : rw.length = 4)
    (hs : (lo32 rw 0).toNat = x.rd.slots.length) (hc : (hi32 rw 0).toNat = x.ms.length) :
    (genSig nd).xcells x = (((x.wR ↦₃₂ᵣ BitVec.ofNat 32 x.rd.slots.length) ∗
      ((x.wR + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 x.ms.length) ∗ ((x.wR + 8#64) ↦₆₄ᵣ rw.getD 1 0#64)) ∗
      (((x.wR + 16#64) ↦₆₄ᵣ rw.getD 2 0#64) ∗ ((x.wR + 24#64) ↦₆₄ᵣ rw.getD 3 0#64) ∗ (genSig nd).xcells x)) := by
  have hs' : BitVec.setWidth 32 (rw.getD 0 0#64) = BitVec.ofNat 32 x.rd.slots.length := gl_bv32_of_toNat hs
  have hc' : BitVec.setWidth 32 (rw.getD 0 0#64 >>> 32) = BitVec.ofNat 32 x.ms.length := gl_bv32_of_toNat hc
  conv => lhs; rw [gl_xc_rec nd hin]
  rw [gl_words4 _ _ hl, gl_ro64_lohi x.wR (rw.getD 0 0#64), hs', hc']
  simp only [sepConj_assoc]

omit [XHost] in
theorem gl_lo32_3 (w0 w1 w2 : BitVec 64) (sw : List (BitVec 64)) (i : Nat) :
    lo32 (w0 :: w1 :: w2 :: sw) (i + 3) = lo32 sw i := by
  show BitVec.setWidth 32 ((w0 :: w1 :: w2 :: sw).getD (i + 1 + 1 + 1) 0#64) = BitVec.setWidth 32 (sw.getD i 0#64)
  rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]

omit [XHost] in
theorem gl_hi32_3 (w0 w1 w2 : BitVec 64) (sw : List (BitVec 64)) (i : Nat) :
    hi32 (w0 :: w1 :: w2 :: sw) (i + 3) = hi32 sw i := by
  show BitVec.setWidth 32 ((w0 :: w1 :: w2 :: sw).getD (i + 1 + 1 + 1) 0#64 >>> 32) =
    BitVec.setWidth 32 (sw.getD i 0#64 >>> 32)
  rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]

omit [XHost] in
theorem gl_Ps_cons (w0 w1 w2 : BitVec 64) (sw : List (BitVec 64)) (n : Nat) :
    gl_Ps (w0 :: w1 :: w2 :: sw) (n + 1) = w2 :: gl_Ps sw n := by
  unfold gl_Ps
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rw [List.cons.injEq]
  refine ⟨?_, ?_⟩
  · show (w0 :: w1 :: w2 :: sw).getD (0 + 1 + 1) 0#64 = w2
    rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero]
  · apply List.map_congr_left
    intro j _
    show (w0 :: w1 :: w2 :: sw).getD (3 * (j + 1) + 2) 0#64 = sw.getD (3 * j + 2) 0#64
    rw [show 3 * (j + 1) + 2 = (3 * j + 2) + 1 + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
      List.getD_cons_succ]

omit [XHost] in
/-- **A SLOT array's words are the read-only SLOT array** of the slots `GSlots` reads from them (`CSL_KIND`,
`CSL_M` the halves of word `3j`; `CSL_A`, `CSL_B` of word `3j+1`; `CSL_P` word `3j+2`). -/
theorem gl_slotArr : ∀ (slots : List ClassSlot) (sw : List (BitVec 64)) (A : BitVec 64),
    sw.length = 3 * slots.length →
    (∀ j (hj : j < slots.length), lo32 sw (3 * j) = G4T.MinorSlot.slotKind slots[j] ∧
      hi32 sw (3 * j) = G4T.MinorSlot.slotM slots[j] ∧ lo32 sw (3 * j + 1) = G4T.MinorSlot.slotA slots[j] ∧
      hi32 sw (3 * j + 1) = G4T.MinorSlot.slotB slots[j]) →
    (A ↦₆₄ᵣ* sw) = G4T.MinorSlot.slotArrRO A slots (gl_Ps sw slots.length)
  | [], sw, A, hl, _ => by
    have : sw = [] := by simpa using hl
    subst this; rfl
  | sl :: sls, sw, A, hl, hf => by
    obtain ⟨w0, w1, w2, sw', rfl⟩ : ∃ a b c d, sw = a :: b :: c :: d := by
      rcases sw with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩
      · simp only [List.length_nil, List.length_cons] at hl; omega
      · simp only [List.length_nil, List.length_cons] at hl; omega
      · simp only [List.length_nil, List.length_cons] at hl; omega
      · exact ⟨a, b, c, d, rfl⟩
    have hl' : sw'.length = 3 * sls.length := by simp only [List.length_cons] at hl; omega
    have hf' : ∀ j (hj : j < sls.length), lo32 sw' (3 * j) = G4T.MinorSlot.slotKind sls[j] ∧
        hi32 sw' (3 * j) = G4T.MinorSlot.slotM sls[j] ∧ lo32 sw' (3 * j + 1) = G4T.MinorSlot.slotA sls[j] ∧
        hi32 sw' (3 * j + 1) = G4T.MinorSlot.slotB sls[j] := by
      intro j hj
      have h := hf (j + 1) (by simp only [List.length_cons]; omega)
      rw [show 3 * (j + 1) = 3 * j + 3 by omega, show 3 * j + 3 + 1 = (3 * j + 1) + 3 by omega,
        gl_lo32_3, gl_hi32_3, gl_lo32_3, gl_hi32_3] at h
      simpa only [List.getElem_cons_succ] using h
    obtain ⟨hk, hm, ha, hb⟩ := hf 0 (by simp)
    have hk' : BitVec.setWidth 32 w0 = G4T.MinorSlot.slotKind sl := hk
    have hm' : BitVec.setWidth 32 (w0 >>> 32) = G4T.MinorSlot.slotM sl := hm
    have ha' : BitVec.setWidth 32 w1 = G4T.MinorSlot.slotA sl := ha
    have hb' : BitVec.setWidth 32 (w1 >>> 32) = G4T.MinorSlot.slotB sl := hb
    have e16 : A + 8#64 + 8#64 = A + 16#64 := by rw [BitVec.add_assoc]; rfl
    have e24 : A + 16#64 + 8#64 = A + 24#64 := by rw [BitVec.add_assoc]; rfl
    have e12 : A + 8#64 + 4#64 = A + 12#64 := by rw [BitVec.add_assoc]; rfl
    rw [pointsToWords64RO_cons, pointsToWords64RO_cons, pointsToWords64RO_cons, e16, e24,
      gl_ro64_lohi A w0, gl_ro64_lohi (A + 8#64) w1, e12, hk', hm', ha', hb',
      gl_slotArr sls sw' (A + 24#64) hl' hf', List.length_cons, gl_Ps_cons]
    simp only [G4T.MinorSlot.slotArrRO, G4T.MinorSlot.slotCellsRO_eq, G4T.MinorSlot.SlotCellsRO, sepConj_assoc]

theorem gl_xc_rdro (nd : Nat) {x : GenA} {rw sw : List (BitVec 64)} (hin : InRO x.R x.wR rw) (hl : rw.length = 4)
    (hs : (lo32 rw 0).toNat = x.rd.slots.length) (hc : (hi32 rw 0).toNat = x.ms.length)
    (hsw : InRO x.R (rw.getD 1 0#64) sw) (hswl : sw.length = 3 * x.rd.slots.length)
    (hf : ∀ j (hj : j < x.rd.slots.length), lo32 sw (3 * j) = G4T.MinorSlot.slotKind x.rd.slots[j] ∧
      hi32 sw (3 * j) = G4T.MinorSlot.slotM x.rd.slots[j] ∧ lo32 sw (3 * j + 1) = G4T.MinorSlot.slotA x.rd.slots[j] ∧
      hi32 sw (3 * j + 1) = G4T.MinorSlot.slotB x.rd.slots[j]) :
    (genSig nd).xcells x = (G4T.MinorSlot.RdRO x.wR x.rd x.ms.length (rw.getD 1 0#64) (rw.getD 2 0#64)
        (gl_Ps sw x.rd.slots.length) ∗ (((x.wR + 24#64) ↦₆₄ᵣ rw.getD 3 0#64) ∗ (genSig nd).xcells x)) := by
  have e1 := gl_xc_rd nd hin hl hs hc
  have e2 := gl_xc_rec nd hsw
  conv => lhs; rw [e1, e2]
  rw [gl_slotArr x.rd.slots sw _ hswl hf]
  simp only [G4T.MinorSlot.RdRO, G4T.MinorSlot.RdCellsRO, sepConj_assoc]
  rw [sepConj_left_comm ((x.wR + 24#64) ↦₆₄ᵣ rw.getD 3 0#64)]

/-- **From `GSlots`**: the word facts `gl_xc_rdro` takes, the SLOT array readable (`RdOK slotsA (24 nSlots)`). -/
theorem gl_gslots {R : RO} {R32 : RO32} {SA : BitVec 64} {slots : List ClassSlot} (hsl : GSlots R R32 SA slots)
    (hacc : ROAcc R) :
    ∃ sw, InRO R SA sw ∧ sw.length = 3 * slots.length ∧
      (∀ j (hj : j < slots.length), lo32 sw (3 * j) = G4T.MinorSlot.slotKind slots[j] ∧
        hi32 sw (3 * j) = G4T.MinorSlot.slotM slots[j] ∧ lo32 sw (3 * j + 1) = G4T.MinorSlot.slotA slots[j] ∧
        hi32 sw (3 * j + 1) = G4T.MinorSlot.slotB slots[j]) ∧ RdOK SA (24 * slots.length) := by
  obtain ⟨sw, hin, hl, hj⟩ := hsl
  refine ⟨sw, hin, hl, fun j hj' => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hj j hj'
    exact ⟨h1, h2, h3, h4⟩
  · have := gl_inRO_rd hin hacc
    rwa [hl, ← Nat.mul_assoc] at this

/-- A byte of the chunks: of a 64-bit chunk of `R`, or of a u32 chunk of `R32`. -/
def gl_ChunkAddr (R : RO) (R32 : RO32) (a : BitVec 64) : Prop :=
  (∃ c ∈ R, ∃ j, j < c.2.length ∧ ∃ k, k < 8 ∧ a = c.1 + BitVec.ofNat 64 (8 * j + k)) ∨
    ∃ c ∈ R32, ∃ j, j < c.2.length ∧ ∃ k, k < 4 ∧ a = c.1 + BitVec.ofNat 64 (4 * j + k)

/-- The `n` bytes from `a` are bytes of the chunks. -/
def gl_InRange (R : RO) (R32 : RO32) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → gl_ChunkAddr R R32 (a + BitVec.ofNat 64 i)

/-- **`P` lies in the chunks**: in every heap of `P` beside (cell-disjoint from) a heap of the chunks, every cell
is at a byte of the chunks and no mapping token is set. -/
def gl_InDom (R : RO) (R32 : RO32) (P : SepProp) : Prop :=
  ∀ h h' : Heap, P.holds h → (ROCells R ∗ ROCells32 R32).holds h' →
    (∀ a, Heap.CellDisjoint (h.phys a) (h'.phys a)) →
    (∀ a c, h.phys a = some c → gl_ChunkAddr R R32 a) ∧ ∀ a, h.mapped a = false

omit [XHost] in
/-- Byte `k` of a read-only u32 cell is a read-only cell at `a + k` (the twin of `cellAt_ro64`). -/
theorem gl_cellAt_ro32 (a : BitVec 64) (v : BitVec 32) (k : Nat) (hk : k < 4) :
    Drv.ROCohProof.CellAt (a ↦₃₂ᵣ v) (a + BitVec.ofNat 64 k) (.ro (v.extractLsb' (8 * k) 8)) := by
  unfold pointsTo32RO
  match k, hk with
  | 0, _ => exact Drv.ROCohProof.CellAt.left (Drv.ROCohProof.cellAt_ro8 _ _)
  | 1, _ => exact Drv.ROCohProof.CellAt.right (Drv.ROCohProof.CellAt.left (Drv.ROCohProof.cellAt_ro8 _ _))
  | 2, _ => exact Drv.ROCohProof.CellAt.right (Drv.ROCohProof.CellAt.right
      (Drv.ROCohProof.CellAt.left (Drv.ROCohProof.cellAt_ro8 _ _)))
  | 3, _ => exact Drv.ROCohProof.CellAt.right (Drv.ROCohProof.CellAt.right
      (Drv.ROCohProof.CellAt.right (Drv.ROCohProof.cellAt_ro8 _ _)))
  | k + 4, h => exact absurd h (by omega)

omit [XHost] in
/-- Byte `k` of cell `j` of a read-only u32 run is a read-only cell at `a + 4 j + k`. -/
theorem gl_cellAt_words32 (ws : List (BitVec 32)) (a : BitVec 64) (j : Nat) (hj : j < ws.length) (k : Nat)
    (hk : k < 4) :
    Drv.ROCohProof.CellAt (a ↦₃₂ᵣ* ws) (a + BitVec.ofNat 64 (4 * j + k)) (.ro (ws[j].extractLsb' (8 * k) 8)) := by
  induction ws generalizing a j with
  | nil => simp at hj
  | cons w ws ih =>
    unfold ConLecheX86.Prove.F9.pointsToWords32RO
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact Drv.ROCohProof.CellAt.left (gl_cellAt_ro32 a w k hk)
    | succ j =>
      have e : a + BitVec.ofNat 64 (4 * (j + 1) + k) = (a + 4#64) + BitVec.ofNat 64 (4 * j + k) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        congr 2
        omega
      rw [e]
      exact Drv.ROCohProof.CellAt.right (ih (a + 4#64) j (by simp at hj; omega))

omit [XHost] in
/-- Every byte of every u32 chunk is a read-only cell of every heap of `ROCells32 R32`. -/
theorem gl_cellAt_cells32 {R32 : RO32} {c : BitVec 64 × List (BitVec 32)} (hc : c ∈ R32) (j : Nat)
    (hj : j < c.2.length) (k : Nat) (hk : k < 4) :
    Drv.ROCohProof.CellAt (ROCells32 R32) (c.1 + BitVec.ofNat 64 (4 * j + k)) (.ro (c.2[j].extractLsb' (8 * k) 8)) := by
  induction R32 with
  | nil => cases hc
  | cons d R ih =>
    unfold ROCells32
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Drv.ROCohProof.CellAt.left (gl_cellAt_words32 _ _ j hj k hk)
    · exact Drv.ROCohProof.CellAt.right (ih hc)

omit [XHost] in
/-- Every byte of the chunks is a read-only cell of every heap of the chunks. -/
theorem gl_chunk_ro {R : RO} {R32 : RO32} {a : BitVec 64} (ha : gl_ChunkAddr R R32 a) {h : Heap}
    (hh : (ROCells R ∗ ROCells32 R32).holds h) : ∃ b, h.phys a = some (.ro b) := by
  rcases ha with ⟨cn, hcn, j, hj, k, hk, ha⟩ | ⟨cn, hcn, j, hj, k, hk, ha⟩
  · subst ha
    exact ⟨_, Drv.ROCohProof.CellAt.left (Q := ROCells32 R32) (Drv.ROCohProof.cellAt_cells hcn j hj k hk) h hh⟩
  · subst ha
    exact ⟨_, Drv.ROCohProof.CellAt.right (P := ROCells R) (gl_cellAt_cells32 hcn j hj k hk) h hh⟩

omit [XHost] in
/-- **The way back**: a copy that lies in the chunks merges into them. -/
theorem gl_absorb {R : RO} {R32 : RO32} {P : SepProp} (hP : gl_InDom R R32 P) :
    P ∗ (ROCells R ∗ ROCells32 R32) ⊢ ROCells R ∗ ROCells32 R32 := by
  rintro h ⟨h1, h2, hd, rfl, h1P, h2R⟩
  obtain ⟨hdom, hmap⟩ := hP h1 h2 h1P h2R hd.1
  have e : h1.union h2 = h2 := by
    apply Heap.ext
    · funext a
      rw [Heap.union_phys]
      cases hc : h1.phys a with
      | none => rfl
      | some c =>
        obtain ⟨b, h2c⟩ := gl_chunk_ro (hdom a c hc) h2R
        rcases hd.1 a with h0 | h0 | ⟨b', hb1, hb2⟩
        · rw [hc] at h0; cases h0
        · rw [h2c] at h0; cases h0
        · rw [hc] at hb1; rw [hb1, hb2]; rfl
    · funext a
      rw [Heap.union_mapped, hmap a, Bool.false_or]
  rw [e]; exact h2R

omit [XHost] in
/-- The way back beside the rest of the lent cells. -/
theorem gl_absorb_xc {R : RO} {R32 : RO32} {P C : SepProp} (hP : gl_InDom R R32 P) :
    P ∗ ((ROCells R ∗ ROCells32 R32) ∗ C) ⊢ (ROCells R ∗ ROCells32 R32) ∗ C := by
  rw [← sepConj_assoc]; exact sepConj_mono_left (gl_absorb hP)

omit [XHost] in
theorem gl_cd_left {h1 h2 h' : Heap} (hcd : ∀ a, Heap.CellDisjoint ((h1.union h2).phys a) (h'.phys a)) :
    ∀ a, Heap.CellDisjoint (h1.phys a) (h'.phys a) := by
  intro a
  have := hcd a
  rw [Heap.union_phys] at this
  cases hc : h1.phys a with
  | none => exact Or.inl rfl
  | some c => rw [hc] at this; exact this

omit [XHost] in
theorem gl_cd_right {h1 h2 h' : Heap} (hd : h1.Disjoint h2)
    (hcd : ∀ a, Heap.CellDisjoint ((h1.union h2).phys a) (h'.phys a)) :
    ∀ a, Heap.CellDisjoint (h2.phys a) (h'.phys a) := by
  intro a
  rcases hd.1 a with h0 | h0 | ⟨b, hb1, hb2⟩
  · have := hcd a
    rw [Heap.union_phys, h0] at this
    exact this
  · rw [h0]; exact Or.inl rfl
  · rw [hb2, ← hb1]; exact gl_cd_left hcd a

omit [XHost] in
theorem gl_InDom_emp (R : RO) (R32 : RO32) : gl_InDom R R32 emp := by
  intro h _ hh _ _
  have : h = Heap.empty := hh
  subst this
  exact ⟨fun a c hc => by simp at hc, fun _ => rfl⟩

omit [XHost] in
theorem gl_InDom_pure (R : RO) (R32 : RO32) (φ : Prop) : gl_InDom R R32 ⌜φ⌝ := by
  intro h _ hh _ _
  obtain ⟨rfl, -⟩ := hh
  exact ⟨fun a c hc => by simp at hc, fun _ => rfl⟩

omit [XHost] in
/-- **A part that may use what the left part's heap shows**. -/
theorem gl_InDom_dep {R : RO} {R32 : RO32} {P Q : SepProp} (hP : gl_InDom R R32 P)
    (hQ : ∀ h h', P.holds h → (ROCells R ∗ ROCells32 R32).holds h' →
      (∀ a, Heap.CellDisjoint (h.phys a) (h'.phys a)) → gl_InDom R R32 Q) : gl_InDom R R32 (P ∗ Q) := by
  rintro h h' ⟨h1, h2, hd, rfl, h1P, h2Q⟩ hR hcd
  have c1 := gl_cd_left hcd
  obtain ⟨d1, m1⟩ := hP h1 h' h1P hR c1
  obtain ⟨d2, m2⟩ := hQ h1 h' h1P hR c1 h2 h' h2Q hR (gl_cd_right hd hcd)
  refine ⟨fun a c hc => ?_, fun a => ?_⟩
  · rw [Heap.union_phys] at hc
    cases hc1 : h1.phys a with
    | none => rw [hc1] at hc; exact d2 a c hc
    | some c1 => exact d1 a c1 hc1
  · rw [Heap.union_mapped, m1 a, m2 a]; rfl

omit [XHost] in
theorem gl_InDom_sep {R : RO} {R32 : RO32} {P Q : SepProp} (hP : gl_InDom R R32 P) (hQ : gl_InDom R R32 Q) :
    gl_InDom R R32 (P ∗ Q) :=
  gl_InDom_dep hP fun _ _ _ _ _ => hQ

omit [XHost] in
theorem gl_InDom_ex {α : Sort _} {R : RO} {R32 : RO32} {P : α → SepProp} (h : ∀ x, gl_InDom R R32 (P x)) :
    gl_InDom R R32 (∃∗ x, P x) := by
  rintro hh h' ⟨x, hx⟩ hR hcd
  exact h x hh h' hx hR hcd

omit [XHost] in
theorem gl_InDom_ro8 {R : RO} {R32 : RO32} {a : BitVec 64} {b : BitVec 8} (ha : gl_ChunkAddr R R32 a) :
    gl_InDom R R32 (a ↦₈ᵣ b) := by
  intro h _ hh _ _
  have : h = Heap.singletonRO a b := hh
  subst this
  refine ⟨fun x c hc => ?_, fun _ => rfl⟩
  simp only [Heap.singletonRO] at hc
  split at hc
  · rename_i hx; rw [hx]; exact ha
  · cases hc

omit [XHost] in
theorem gl_InRange_mono {R : RO} {R32 : RO32} {a : BitVec 64} {m n : Nat} (hle : m ≤ n)
    (h : gl_InRange R R32 a n) : gl_InRange R R32 a m :=
  fun i hi => h i (by omega)

omit [XHost] in
theorem gl_InRange_shift {R : RO} {R32 : RO32} {a : BitVec 64} {d n : Nat} (h : gl_InRange R R32 a (d + n)) :
    gl_InRange R R32 (a + BitVec.ofNat 64 d) n := by
  intro i hi
  have := h (d + i) (by omega)
  rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

omit [XHost] in
theorem gl_InRange_of_InRO {R : RO} {R32 : RO32} {a : BitVec 64} {x : List (BitVec 64)} (h : InRO R a x) :
    gl_InRange R R32 a (8 * x.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  intro i hi
  refine Or.inl ⟨c, hc, o + i / 8, by omega, i % 8, Nat.mod_lt _ (by omega), ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega

omit [XHost] in
theorem gl_InRange_of_InRO32 {R : RO} {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (h : InRO32 R32 a ws) :
    gl_InRange R R32 a (4 * ws.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  intro i hi
  refine Or.inr ⟨c, hc, o + i / 4, by omega, i % 4, Nat.mod_lt _ (by omega), ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 2
  omega

omit [XHost] in
theorem gl_InDom_bytes {R : RO} {R32 : RO32} : ∀ (a : BitVec 64) (bs : List (BitVec 8)),
    gl_InRange R R32 a bs.length → gl_InDom R R32 (a ↦ᵣ bs)
  | _, [], _ => gl_InDom_emp R R32
  | a, b :: bs, h => by
    rw [pointsToBytesRO_cons]
    refine gl_InDom_sep (gl_InDom_ro8 ?_) (gl_InDom_bytes (a + 1#64) bs ?_)
    · have := h 0 (by simp)
      rwa [BitVec.add_zero] at this
    · exact gl_InRange_shift (d := 1) (by simpa [Nat.add_comm] using h)

omit [XHost] in
theorem gl_InDom_ro32 {R : RO} {R32 : RO32} {a : BitVec 64} {v : BitVec 32} (h : gl_InRange R R32 a 4) :
    gl_InDom R R32 (a ↦₃₂ᵣ v) := by
  rw [pointsTo32RO_eq]; exact gl_InDom_bytes a _ h

omit [XHost] in
theorem gl_InDom_ro64 {R : RO} {R32 : RO32} {a v : BitVec 64} (h : gl_InRange R R32 a 8) :
    gl_InDom R R32 (a ↦₆₄ᵣ v) := by
  rw [pointsTo64RO_eq]; exact gl_InDom_bytes a _ h

omit [XHost] in
theorem gl_InDom_words64 {R : RO} {R32 : RO32} : ∀ (a : BitVec 64) (ws : List (BitVec 64)),
    gl_InRange R R32 a (8 * ws.length) → gl_InDom R R32 (a ↦₆₄ᵣ* ws)
  | _, [], _ => gl_InDom_emp R R32
  | a, w :: ws, h => by
    have h' : gl_InRange R R32 a (8 + 8 * ws.length) := by
      have e : 8 * (w :: ws).length = 8 + 8 * ws.length := by simp only [List.length_cons]; omega
      rw [e] at h; exact h
    rw [pointsToWords64RO_cons]
    exact gl_InDom_sep (gl_InDom_ro64 (gl_InRange_mono (by omega) h'))
      (gl_InDom_words64 (a + 8#64) ws (gl_InRange_shift h'))

omit [XHost] in
theorem gl_InDom_words32 {R : RO} {R32 : RO32} : ∀ (a : BitVec 64) (vs : List (BitVec 32)),
    gl_InRange R R32 a (4 * vs.length) → gl_InDom R R32 (ConLecheX86.Prove.F9.pointsToWords32RO a vs)
  | _, [], _ => gl_InDom_emp R R32
  | a, v :: vs, h => by
    have h' : gl_InRange R R32 a (4 + 4 * vs.length) := by
      have e : 4 * (v :: vs).length = 4 + 4 * vs.length := by simp only [List.length_cons]; omega
      rw [e] at h; exact h
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact gl_InDom_sep (gl_InDom_ro32 (gl_InRange_mono (by omega) h'))
      (gl_InDom_words32 (a + 4#64) vs (gl_InRange_shift h'))

omit [XHost] in
theorem gl_coh_words {R : RO} {R32 : RO32} {a : BitVec 64} {x y : List (BitVec 64)} (hx : InRO R a x)
    (hl : y.length = x.length) {h h' : Heap} (hy : (a ↦₆₄ᵣ* y).holds h)
    (hR : (ROCells R ∗ ROCells32 R32).holds h')
    (hcd : ∀ b, Heap.CellDisjoint (h.phys b) (h'.phys b)) : y = x := by
  apply List.ext_getElem hl
  intro j hjy hjx
  apply Drv.ROCohProof.word_of_bytes
  intro k hk
  have h1 := Drv.ROCohProof.cellAt_words y a j hjy k hk h hy
  have h2 := Drv.ROCohProof.CellAt.left (Q := ROCells32 R32) (Drv.ROCohProof.cellAt_run hx j hjx k hk) h' hR
  have := hcd (a + BitVec.ofNat 64 (8 * j + k))
  rw [h1, h2] at this
  rcases this with h0 | h0 | ⟨b, hb1, hb2⟩
  · cases h0
  · cases h0
  · exact (HeapCell.ro.inj (Option.some.inj hb1)).trans (HeapCell.ro.inj (Option.some.inj hb2)).symm

omit [XHost] in
theorem gl_InDom_words_sep {R : RO} {R32 : RO32} {a : BitVec 64} {x y : List (BitVec 64)} {Q : SepProp}
    (hx : InRO R a x) (hl : y.length = x.length) (hQ : y = x → gl_InDom R R32 Q) :
    gl_InDom R R32 ((a ↦₆₄ᵣ* y) ∗ Q) :=
  gl_InDom_dep (gl_InDom_words64 a y (hl ▸ gl_InRange_of_InRO hx))
    fun _ _ hy hR hcd => hQ (gl_coh_words hx hl hy hR hcd)

/-! ### The records `ib_classes_nfs` and `ib_classes_ctors` read lie in the chunks -/

omit [XHost] in
theorem gl_len_of_map {vs ws : List (BitVec 32)} {hs : List Handle} (h1 : vs.map BitVec.toNat = hs)
    (h2 : ws.map BitVec.toNat = hs) : vs.length = ws.length := by
  have e1 := congrArg List.length h1
  have e2 := congrArg List.length h2
  simp only [List.length_map] at e1 e2
  omega

theorem gl_InDom_hs {R : RO} {R32 : RO32} {L : BitVec 64} {hs : List Handle} (h : U32In R32 L hs) :
    gl_InDom R R32 (HsRO L hs) := by
  obtain ⟨w, hw, hmap⟩ := h
  unfold HsRO
  refine gl_InDom_ex fun vs => gl_InDom_dep (gl_InDom_pure _ _ _) fun _ _ hp _ _ => gl_InDom_words32 L vs ?_
  rw [gl_len_of_map hp.2.1 hmap]
  exact gl_InRange_of_InRO32 hw

theorem gl_InDom_nfs {R : RO} {R32 : RO32} {c : BitVec 64} {e : NestCtorNf} (h : GNfs R R32 c e) :
    gl_InDom R R32 (NfsRO c e) := by
  obtain ⟨nw0, hin, hok, hu⟩ := h
  unfold NfsRO
  refine gl_InDom_ex fun nw => gl_InDom_dep (gl_InDom_pure _ _ _) fun _ _ hp _ _ => ?_
  have hl : nw.length = nw0.length := by rw [hp.2.1.len, hok.len]
  exact gl_InDom_words_sep hin hl fun e' => by subst e'; exact gl_InDom_hs hu

theorem gl_InDom_nfsCells {R : RO} {R32 : RO32} : ∀ (as : List (BitVec 64)) (es : List NestCtorNf),
    as.length = es.length → (∀ i (hi : i < es.length), GNfs R R32 (as.getD i 0#64) es[i]) →
    gl_InDom R R32 (nfsCellsRO as es)
  | [], _, _, _ => gl_InDom_emp R R32
  | _ :: _, [], _, _ => gl_InDom_emp R R32
  | a :: as, e :: es, hl, h => by
    show gl_InDom R R32 (NfsRO a e ∗ nfsCellsRO as es)
    refine gl_InDom_sep (gl_InDom_nfs (h 0 (by simp))) (gl_InDom_nfsCells as es (by simpa using hl) fun i hi => ?_)
    exact h (i + 1) (by simp; omega)

def gl_tblW (T : BitVec 64) (as : List (BitVec 64)) (es : List NestCtorNf) : SepProp :=
  ⌜as.length = es.length ∧ RdOK T (8 * as.length)⌝ ∗ (T ↦₆₄ᵣ* as) ∗ nfsCellsRO as es

theorem gl_InDom_tbl {R : RO} {R32 : RO32} {T : BitVec 64} {as0 : List (BitVec 64)} {es : List NestCtorNf}
    (h : GTbl R R32 T as0 es) : gl_InDom R R32 (NfsTblRO T es) := by
  obtain ⟨hin, hl0, hg⟩ := h
  unfold NfsTblRO
  refine gl_InDom_ex fun as => gl_InDom_dep (gl_InDom_pure _ _ _) fun _ _ hp _ _ => ?_
  have hl : as.length = as0.length := by rw [hp.2.1, hl0]
  exact gl_InDom_words_sep hin hl fun e' => by subst e'; exact gl_InDom_nfsCells _ _ hl0 hg

/-- `gl_InDom_tbl` at the pinned words. -/
theorem gl_InDom_tblW {R : RO} {R32 : RO32} {T : BitVec 64} {as : List (BitVec 64)} {es : List NestCtorNf}
    (h : GTbl R R32 T as es) : gl_InDom R R32 (gl_tblW T as es) := by
  obtain ⟨hin, hl0, hg⟩ := h
  unfold gl_tblW
  refine gl_InDom_dep (gl_InDom_pure _ _ _) fun _ _ _ _ _ => ?_
  exact gl_InDom_words_sep hin rfl fun _ => gl_InDom_nfsCells _ _ hl0 hg

theorem gl_InDom_cs {R : RO} {R32 : RO32} {C : BitVec 64} {cs : List (CValH × Nat)} {cw0 : List (BitVec 64)}
    (Loc : BitVec 64 → List Handle → Prop) (hin : InRO R C cw0) (hrep : CsRep cs cw0) :
    gl_InDom R R32 (CsRO C cs Loc) := by
  unfold CsRO
  refine gl_InDom_ex fun cw => gl_InDom_dep (gl_InDom_pure _ _ _) fun _ _ hp _ _ => ?_
  have hl : cw.length = cw0.length := by rw [hp.2.1.1, hrep.1]
  exact gl_InDom_words64 C cw (hl ▸ gl_InRange_of_InRO hin)

/-- **`GTm` at given TMAJ words `tm`** (`GTm R R32 b a M` is `∃ tm, gl_GTmW R R32 b a M tm`): what `msROw` is stated at. -/
def gl_GTmW (R : RO) (R32 : RO32) (b : Blk) (E : ConLecheX86.Prove.Env.EnvImg) (a : BitVec 64) (M : TargetMajor)
    (tm : List (BitVec 64)) : Prop :=
  ∃ cw nw, InRO R a tm ∧ TmOK M tm ∧ U32In R32 (tmDs tm) M.ds ∧ U32In R32 (tmPfvs tm) M.pfvs ∧
    InRO R (tmCtors tm) cw ∧ CsRep M.ctors cw ∧
    (∀ j (hj : j < M.ctors.length), M.member.isSome → LpsBoth R b (csLps cw j) (M.ctors[j]).1.levelParams) ∧
    (∀ j (hj : j < M.ctors.length), M.member.isNone →
      ConLecheX86.F2.Prove.F11.Nest.LpsEnv E (csLps cw j) (M.ctors[j]).1.levelParams) ∧
    InRO R (tmNfs tm) nw ∧ nw.length = M.nfs.length ∧
    ∀ i (hi : i < M.nfs.length), GNfs R R32 (nw.getD i 0#64) M.nfs[i]

omit [XHost] in
theorem gl_GTm_iff {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} {a : BitVec 64} {M : TargetMajor} :
    GTm R R32 b E a M ↔ ∃ tm, gl_GTmW R R32 b E a M tm := Iff.rfl

/-- **An MS at given words** `msw` (TMAJ `c` at `a + 64 c`, its words `msw[c]`). -/
def gl_GMsW (R : RO) (R32 : RO32) (b : Blk) (E : ConLecheX86.Prove.Env.EnvImg) (a : BitVec 64) (ms : List TargetMajor)
    (msw : List (List (BitVec 64))) : Prop :=
  msw.length = ms.length ∧
    ∀ c (hc : c < ms.length) (hc' : c < msw.length), gl_GTmW R R32 b E (a + BitVec.ofNat 64 (64 * c)) ms[c] msw[c]

omit [XHost] in
/-- `GMs` gives the classes' words. -/
theorem gl_GMs_words {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} {a : BitVec 64} {ms : List TargetMajor}
    (h : GMs R R32 b E a ms) : ∃ msw, gl_GMsW R R32 b E a ms msw := by
  refine ⟨List.ofFn fun c : Fin ms.length => Classical.choose (gl_GTm_iff.mp (h c.1 c.2)), by simp, ?_⟩
  intro c hc hc'
  rw [List.getElem_ofFn]
  exact Classical.choose_spec (gl_GTm_iff.mp (h c hc))

omit [XHost] in
theorem gl_GMsW_cons {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} {a : BitVec 64} {M : TargetMajor}
    {ms : List TargetMajor} {tm : List (BitVec 64)} {msw : List (List (BitVec 64))}
    (h : gl_GMsW R R32 b E a (M :: ms) (tm :: msw)) :
    gl_GTmW R R32 b E a M tm ∧ gl_GMsW R R32 b E (a + 64#64) ms msw := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨?_, by simpa using hl, fun c h1 h2 => ?_⟩
  · have := hc 0 (by simp) (by simp)
    rw [show 64 * 0 = 0 from rfl, BitVec.add_zero] at this
    exact this
  · have := hc (c + 1) (by simp; omega) (by simp; omega)
    rw [show a + BitVec.ofNat 64 (64 * (c + 1)) = a + 64#64 + BitVec.ofNat 64 (64 * c) by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega] at this
    exact this

theorem gl_InDom_tmajw {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} {a : BitVec 64} {M : TargetMajor}
    (Loc : BitVec 64 → List Handle → Prop) (h : GTm R R32 b E a M) (tm : List (BitVec 64)) :
    gl_InDom R R32 (TmajROw a M tm Loc) := by
  obtain ⟨tm0, cw, nw, hin, hok, hds, hpf, hcin, hcs, -, -, hnin, hnl, hnf⟩ := h
  unfold TmajROw
  refine gl_InDom_dep (gl_InDom_pure _ _ _) fun _ _ hp _ _ => ?_
  have hl : tm.length = tm0.length := by rw [hp.2.1.len, hok.len]
  refine gl_InDom_words_sep hin hl fun e' => ?_
  subst e'
  exact gl_InDom_sep (gl_InDom_hs hds) (gl_InDom_sep (gl_InDom_hs hpf)
    (gl_InDom_sep (gl_InDom_cs Loc hcin hcs) (gl_InDom_tbl ⟨hnin, hnl, hnf⟩)))

omit [XHost] in
theorem gl_GMs_cons {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} {a : BitVec 64} {M : TargetMajor}
    {ms : List TargetMajor} (h : GMs R R32 b E a (M :: ms)) : GTm R R32 b E a M ∧ GMs R R32 b E (a + 64#64) ms := by
  refine ⟨?_, fun c hc => ?_⟩
  · have := h 0 (by simp)
    rw [show 64 * 0 = 0 from rfl, BitVec.add_zero] at this
    exact this
  · have := h (c + 1) (by simp; omega)
    rw [show a + BitVec.ofNat 64 (64 * (c + 1)) = a + 64#64 + BitVec.ofNat 64 (64 * c) by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega] at this
    exact this

/-- **The MS at its words** lies in the chunks. -/
theorem gl_InDom_msw {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} :
    ∀ (a : BitVec 64) (ms : List TargetMajor) (msw : List (List (BitVec 64))), GMs R R32 b E a ms →
      gl_InDom R R32 (G4.P3.msROw a ms msw)
  | _, [], _, _ => by unfold G4.P3.msROw; exact gl_InDom_emp R R32
  | _, _ :: _, [], _ => by unfold G4.P3.msROw; exact gl_InDom_pure R R32 False
  | a, M :: ms, tm :: msw, h => by
    unfold G4.P3.msROw
    exact gl_InDom_sep (gl_InDom_tmajw _ (gl_GMs_cons h).1 tm) (gl_InDom_msw (a + 64#64) ms msw (gl_GMs_cons h).2)

theorem gl_InDom_shape {R : RO} {R32 : RO32} {pA : BitVec 64} {hdr mw : List (BitVec 64)} (hh : InRO R pA hdr)
    (hm : InRO R (shMembers hdr) mw) : gl_InDom R R32 (G4T.ShapeRO pA hdr mw) := by
  unfold G4T.ShapeRO
  exact gl_InDom_sep (gl_InDom_pure _ _ _) (gl_InDom_sep (gl_InDom_words64 _ _ (gl_InRange_of_InRO hh))
    (gl_InDom_words64 _ _ (gl_InRange_of_InRO hm)))

omit [XHost] in
/-- RD's `RD_NCLS` (4) and `RD_MS` (24) cells lie in the chunks. -/
theorem gl_InDom_rd {R : RO} {R32 : RO32} {o : BitVec 64} {rw : List (BitVec 64)} (hin : InRO R o rw)
    (hl : rw.length = 4) (v : BitVec 32) (w : BitVec 64) :
    gl_InDom R R32 (((o + 4#64) ↦₃₂ᵣ v) ∗ ((o + 24#64) ↦₆₄ᵣ w)) := by
  have hr := gl_InRange_of_InRO (R32 := R32) hin
  rw [hl] at hr
  exact gl_InDom_sep (gl_InDom_ro32 (gl_InRange_shift (d := 4) (gl_InRange_mono (by omega) hr)))
    (gl_InDom_ro64 (gl_InRange_shift (d := 24) (gl_InRange_mono (by omega) hr)))

/-- **`P` is a copy of records of the chunks.** -/
def gl_Cp (R : RO) (R32 : RO32) (P : SepProp) : Prop :=
  ROCells R ∗ ROCells32 R32 ⊢ (ROCells R ∗ ROCells32 R32) ∗ P

omit [XHost] in
theorem gl_Cp_emp (R : RO) (R32 : RO32) : gl_Cp R R32 emp := by
  intro h hh; rw [sepConj_emp]; exact hh

omit [XHost] in
theorem gl_Cp_sep {R : RO} {R32 : RO32} {P Q : SepProp} (hP : gl_Cp R R32 P) (hQ : gl_Cp R R32 Q) :
    gl_Cp R R32 (P ∗ Q) :=
  entails_trans hP (entails_trans (sepConj_mono_left hQ) (Entails.of_eq (by ac_rfl)))

omit [XHost] in
theorem gl_Cp_pure {R : RO} {R32 : RO32} {φ : Prop} {P : SepProp} (hφ : φ) (hP : gl_Cp R R32 P) :
    gl_Cp R R32 (⌜φ⌝ ∗ P) :=
  entails_trans hP (sepConj_mono_right (pure_intro hφ))

omit [XHost] in
theorem gl_Cp_ex {α : Sort _} {R : RO} {R32 : RO32} {P : α → SepProp} (x : α) (hP : gl_Cp R R32 (P x)) :
    gl_Cp R R32 (∃∗ y, P y) :=
  entails_trans hP (sepConj_mono_right (sepExists_intro x))

omit [XHost] in
theorem gl_Cp_words {R : RO} {R32 : RO32} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) :
    gl_Cp R R32 (a ↦₆₄ᵣ* rec) :=
  entails_trans (sepConj_mono_left (ro_take h)) (Entails.of_eq (by ac_rfl))

omit [XHost] in
theorem gl_roPlain_w32 : ∀ (a : BitVec 64) (vs : List (BitVec 32)),
    ROPlain (ConLecheX86.Prove.F9.pointsToWords32RO a vs)
  | _, [] => ROPlain.emp
  | a, v :: vs => by
    rw [ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact (ROPlain.pointsTo32RO a v).sepConj (gl_roPlain_w32 _ vs)

omit [XHost] in
/-- **A copy of a run of a u32 chunk**, the chunk staying whole. -/
theorem gl_chunk32_take (b : BitVec 64) (ws : List (BitVec 32)) (o : Nat) (rec : List (BitVec 32))
    (h : o + rec.length ≤ ws.length) (hr : rec = (ws.drop o).take rec.length) :
    (b ↦₃₂ᵣ* ws) ⊢ (b ↦₃₂ᵣ* ws) ∗ ((b + BitVec.ofNat 64 (4 * o)) ↦₃₂ᵣ* rec) := by
  have e : (b ↦₃₂ᵣ* ws) = ((b + BitVec.ofNat 64 (4 * o)) ↦₃₂ᵣ* rec) ∗
      ((b ↦₃₂ᵣ* ws.take o) ∗ ((b + BitVec.ofNat 64 (4 * o) + BitVec.ofNat 64 (4 * rec.length)) ↦₃₂ᵣ*
        (ws.drop o).drop rec.length)) := by
    conv => lhs; rw [← List.take_append_drop o ws, ← List.take_append_drop rec.length (ws.drop o)]
    rw [ConLecheX86.Prove.F9.words32RO_append, ConLecheX86.Prove.F9.words32RO_append, ← hr, List.length_take,
      Nat.min_eq_left (by omega), sepConj_left_comm]
  rw [e]
  exact entails_trans (sepConj_mono_left (Lend.dup (gl_roPlain_w32 _ rec))) (Entails.of_eq (by ac_rfl))

omit [XHost] in
/-- **A copy of a run of the u32 chunks**, the chunks staying whole. -/
theorem gl_ro32_take {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (h : InRO32 R32 a ws) :
    ROCells32 R32 ⊢ ROCells32 R32 ∗ (a ↦₃₂ᵣ* ws) := by
  induction R32 with
  | nil => obtain ⟨c, hc, -⟩ := h; cases hc
  | cons c R ih =>
    obtain ⟨c', hc', o, rfl, hl, hr⟩ := h
    simp only [ROCells32]
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact entails_trans (sepConj_mono_left (gl_chunk32_take _ _ o ws hl hr)) (Entails.of_eq (by ac_rfl))
    · exact entails_trans (sepConj_mono_right (ih ⟨c', hc', o, rfl, hl, hr⟩)) (Entails.of_eq (by ac_rfl))

/-- A run of the u32 chunks is readable when the chunks are. -/
theorem gl_inRO32_rd {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (h : InRO32 R32 a ws)
    (hR : ROAcc32 R32) : RdOK a (4 * ws.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  have hcR : RdOK c.1 (4 * c.2.length) := by
    induction R32 with
    | nil => cases hc
    | cons d R ih =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hR.1
      · exact ih hR.2 hc'
  intro j hj
  have := hcR (4 * o + j) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  exact this

omit [XHost] in
theorem gl_Cp_words32 {R : RO} {R32 : RO32} {a : BitVec 64} {ws : List (BitVec 32)} (h : InRO32 R32 a ws) :
    gl_Cp R R32 (a ↦₃₂ᵣ* ws) :=
  entails_trans (sepConj_mono_right (gl_ro32_take h)) (Entails.of_eq (by ac_rfl))

omit [XHost] in
/-- **A read-only part of a record of the chunks**: a copy of it. -/
theorem gl_Cp_sub {R : RO} {R32 : RO32} {a : BitVec 64} {w : List (BitVec 64)} {P X : SepProp} (h : InRO R a w)
    (e : (a ↦₆₄ᵣ* w) = (P ∗ X)) (hP : ROPlain P) : gl_Cp R R32 P := by
  have hw : (a ↦₆₄ᵣ* w) ⊢ (a ↦₆₄ᵣ* w) ∗ P := by
    rw [e]
    exact entails_trans (sepConj_mono_left (Lend.dup hP)) (Entails.of_eq (by ac_rfl))
  have h1 : ROCells R ⊢ ROCells R ∗ P := entails_trans (ro_take h) (entails_trans (sepConj_mono_right hw)
    (entails_trans (Entails.of_eq (sepConj_assoc _ _ _).symm) (sepConj_mono_left (ro_give h))))
  exact entails_trans (sepConj_mono_left h1) (Entails.of_eq (by ac_rfl))

/-! ### Copies of the records `ib_classes_nfs` reads -/

/-- **A u32 list of the u32 chunks** (`U32In`, v4): its `HsRO` view. -/
theorem gl_Cp_hs {R : RO} {R32 : RO32} {L : BitVec 64} {hs : List Handle} (h : U32In R32 L hs)
    (hacc32 : ROAcc32 R32) : gl_Cp R R32 (HsRO L hs) := by
  obtain ⟨ws, hin, hmap⟩ := h
  unfold HsRO
  exact gl_Cp_ex ws (gl_Cp_pure ⟨hmap, gl_inRO32_rd hin hacc32⟩ (gl_Cp_words32 hin))

/-- **An NFS cell of the chunks** (`GNfs`). -/
theorem gl_Cp_nfs {R : RO} {R32 : RO32} {c : BitVec 64} {e : NestCtorNf} (h : GNfs R R32 c e) (hacc : ROAcc R)
    (hacc32 : ROAcc32 R32) : gl_Cp R R32 (NfsRO c e) := by
  obtain ⟨nw, hin, hok, hu⟩ := h
  have hrd := gl_inRO_rd hin hacc
  rw [hok.len] at hrd
  unfold NfsRO
  exact gl_Cp_ex nw (gl_Cp_pure ⟨hok, hrd⟩ (gl_Cp_sep (gl_Cp_words hin) (gl_Cp_hs hu hacc32)))

theorem gl_Cp_nfsCells {R : RO} {R32 : RO32} (hacc : ROAcc R) (hacc32 : ROAcc32 R32) :
    ∀ (as : List (BitVec 64)) (es : List NestCtorNf),
      (∀ i (hi : i < es.length), GNfs R R32 (as.getD i 0#64) es[i]) → gl_Cp R R32 (nfsCellsRO as es)
  | [], _, _ => gl_Cp_emp R R32
  | _ :: _, [], _ => gl_Cp_emp R R32
  | a :: as, e :: es, h => by
    show gl_Cp R R32 (NfsRO a e ∗ nfsCellsRO as es)
    exact gl_Cp_sep (gl_Cp_nfs (h 0 (by simp)) hacc hacc32)
      (gl_Cp_nfsCells hacc hacc32 as es fun i hi => h (i + 1) (by simp; omega))

/-- **The positivity table of the chunks** (`GTbl`). -/
theorem gl_Cp_tbl {R : RO} {R32 : RO32} {T : BitVec 64} {as : List (BitVec 64)} {es : List NestCtorNf}
    (h : GTbl R R32 T as es) (hacc : ROAcc R) (hacc32 : ROAcc32 R32) : gl_Cp R R32 (NfsTblRO T es) := by
  obtain ⟨hin, hl, hg⟩ := h
  unfold NfsTblRO
  exact gl_Cp_ex as (gl_Cp_pure ⟨hl, gl_inRO_rd hin hacc⟩
    (gl_Cp_sep (gl_Cp_words hin) (gl_Cp_nfsCells hacc hacc32 as es hg)))

/-- `gl_Cp_tbl` at the pinned words (`gl_tblW`). -/
theorem gl_Cp_tblW {R : RO} {R32 : RO32} {T : BitVec 64} {as : List (BitVec 64)} {es : List NestCtorNf}
    (h : GTbl R R32 T as es) (hacc : ROAcc R) (hacc32 : ROAcc32 R32) : gl_Cp R R32 (gl_tblW T as es) := by
  obtain ⟨hin, hl, hg⟩ := h
  unfold gl_tblW
  exact gl_Cp_pure ⟨hl, gl_inRO_rd hin hacc⟩
    (gl_Cp_sep (gl_Cp_words hin) (gl_Cp_nfsCells hacc hacc32 as es hg))

/-- **A CS array of the chunks**, its LPS lists placed by nothing (`CsRO`'s default). -/
theorem gl_Cp_cs {R : RO} {R32 : RO32} {C : BitVec 64} {cs : List (CValH × Nat)} {cw : List (BitVec 64)}
    (hin : InRO R C cw) (hrep : CsRep cs cw) (hacc : ROAcc R) : gl_Cp R R32 (CsRO C cs) := by
  unfold CsRO
  exact gl_Cp_ex cw (gl_Cp_pure ⟨hrep, fun _ _ => trivial, gl_inRO_rd hin hacc⟩ (gl_Cp_words hin))

/-- **A TMAJ record of the chunks at its words** (`gl_GTmW`; v5: the CS entries' LPS conjunct, asked only for a
member class, is not used: `CsRO`'s default places nothing). -/
theorem gl_Cp_tmajw {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} {a : BitVec 64} {M : TargetMajor}
    {tm : List (BitVec 64)} (h : gl_GTmW R R32 b E a M tm) (hacc : ROAcc R) (hacc32 : ROAcc32 R32) :
    gl_Cp R R32 (TmajROw a M tm) := by
  obtain ⟨cw, nw, hin, hok, hds, hpf, hcin, hcs, -, -, hnin, hnl, hnf⟩ := h
  have hrd := gl_inRO_rd hin hacc
  rw [hok.len] at hrd
  unfold TmajROw
  exact gl_Cp_pure ⟨hok, hrd⟩ (gl_Cp_sep (gl_Cp_words hin) (gl_Cp_sep (gl_Cp_hs hds hacc32)
    (gl_Cp_sep (gl_Cp_hs hpf hacc32) (gl_Cp_sep (gl_Cp_cs hcin hcs hacc)
      (gl_Cp_tbl ⟨hnin, hnl, hnf⟩ hacc hacc32)))))

/-- **An MS of the chunks at its words**. -/
theorem gl_Cp_msw {R : RO} {R32 : RO32} {b : Blk} {E : ConLecheX86.Prove.Env.EnvImg} (hacc : ROAcc R) (hacc32 : ROAcc32 R32) :
    ∀ (a : BitVec 64) (ms : List TargetMajor) (msw : List (List (BitVec 64))), gl_GMsW R R32 b E a ms msw →
      gl_Cp R R32 (G4.P3.msROw a ms msw)
  | _, [], _, _ => by unfold G4.P3.msROw; exact gl_Cp_emp R R32
  | _, _ :: _, [], h => absurd h.1 (by simp)
  | a, M :: ms, tm :: msw, h => by
    unfold G4.P3.msROw
    exact gl_Cp_sep (gl_Cp_tmajw (gl_GMsW_cons h).1 hacc hacc32)
      (gl_Cp_msw (b := b) (E := E) hacc hacc32 (a + 64#64) ms msw (gl_GMsW_cons h).2)

/-- **The SHAPE header and member array of the chunks** (`G4T.ShapeRO`). -/
theorem gl_Cp_shape {R : RO} {R32 : RO32} {pA : BitVec 64} {hdr mw : List (BitVec 64)} (hh : InRO R pA hdr)
    (hm : InRO R (shMembers hdr) mw) (hacc : ROAcc R) : gl_Cp R R32 (G4T.ShapeRO pA hdr mw) := by
  unfold G4T.ShapeRO
  exact gl_Cp_pure ⟨gl_inRO_rd hh hacc, gl_inRO_rd hm hacc⟩ (gl_Cp_sep (gl_Cp_words hh) (gl_Cp_words hm))

omit [XHost] in
/-- **RD's `RD_NCLS` (4) and `RD_MS` (24) cells** of GRd's record `rw` at `o`. -/
theorem gl_Cp_rd {R : RO} {R32 : RO32} {o : BitVec 64} {rw : List (BitVec 64)} (hin : InRO R o rw)
    (hl : rw.length = 4) {n : Nat} (hc : (hi32 rw 0).toNat = n) :
    gl_Cp R R32 (((o + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 n) ∗ ((o + 24#64) ↦₆₄ᵣ rw.getD 3 0#64)) := by
  have hc' : BitVec.setWidth 32 (rw.getD 0 0#64 >>> 32) = BitVec.ofNat 32 n := gl_bv32_of_toNat hc
  refine gl_Cp_sub hin ?_ ((ROPlain.pointsTo32RO _ _).sepConj (ROPlain.pointsTo64RO _ _))
    (X := (o ↦₃₂ᵣ BitVec.setWidth 32 (rw.getD 0 0#64)) ∗ ((o + 8#64) ↦₆₄ᵣ rw.getD 1 0#64) ∗
      ((o + 16#64) ↦₆₄ᵣ rw.getD 2 0#64))
  rw [gl_words4 _ _ hl, gl_ro64_lohi o (rw.getD 0 0#64), hc']
  ac_rfl

/-! ## The stack -/

section Inst

variable (T : TierI)

/-- **What `EntOK` gives** at `P0 T nd made`: `genRecC`'s precondition at the `GenA` part, `GAW`, the chunks
readable. -/
theorem gl_ent {nd : Nat} {made : K → IArgs T GA → G T → SepProp} {a : IArgs T GA}
    (h : EntOK T (P0 T nd made) a) :
    GenIn a.a.toGenA ∧ GenLive a.σ.store a.a.toGenA ∧ GAW a.a ∧ ROAcc a.a.R := by
  obtain ⟨s0, hargs, hacc⟩ := h
  obtain ⟨⟨-, -, -, -, -, -, hin, hl⟩, hw⟩ := hargs.2.2.1
  exact ⟨hin, hl, hw, hacc.2.2.1.1⟩

/-- **The records' words** the fields are stated at: the SHAPE's (`GShape`; `membA` = its `SH_MEMBERS`), RD's
(`GRd`'s record at `wR`; `slotsA`, `msA` = its `RD_SLOTS`, `RD_MS`), the SLOT array's (`GSlots`' at `slotsA`). -/
structure GlW (a : IArgs T GA) where
  hdr : List (BitVec 64)
  mw : List (BitVec 64)
  cw : List (BitVec 64)
  rs : List (BitVec 64)
  rw : List (BitVec 64)
  sw : List (BitVec 64)
  shape : GShape a.a.R a.a.b a.a.pa a.a.p a.a.lv a.a.block hdr mw cw rs
  membA : a.a.membA = shMembers hdr
  rdIn : InRO a.a.R a.a.wR rw
  rdLen : rw.length = 4
  rdS : (lo32 rw 0).toNat = a.a.rd.slots.length
  rdC : (hi32 rw 0).toNat = a.a.ms.length
  slotsA : a.a.slotsA = rw.getD 1 0#64
  msA : a.a.msA = rw.getD 3 0#64
  swIn : InRO a.a.R (rw.getD 1 0#64) sw
  swLen : sw.length = 3 * a.a.rd.slots.length
  swF : ∀ j (hj : j < a.a.rd.slots.length), lo32 sw (3 * j) = G4T.MinorSlot.slotKind a.a.rd.slots[j] ∧
    hi32 sw (3 * j) = G4T.MinorSlot.slotM a.a.rd.slots[j] ∧
    lo32 sw (3 * j + 1) = G4T.MinorSlot.slotA a.a.rd.slots[j] ∧
    hi32 sw (3 * j + 1) = G4T.MinorSlot.slotB a.a.rd.slots[j]
  swRd : RdOK (rw.getD 1 0#64) (24 * a.a.rd.slots.length)
  fits : ∀ sl ∈ a.a.rd.slots, G4T.MinorSlot.SlotFits sl
  ms : GMs a.a.R a.a.R32 a.a.b a.a.E (rw.getD 3 0#64) a.a.ms
  pay : ∀ j (hj : j < a.a.rd.slots.length), GPayload a.a.R32 a.a.rd.slots[j] (sw.getD (3 * j + 2) 0#64)
  /-- The classes' TMAJ words. -/
  msw : List (List (BitVec 64))
  mswF : gl_GMsW a.a.R a.a.R32 a.a.b a.a.E (rw.getD 3 0#64) a.a.ms msw

/-- `EntOK` gives the words. -/
theorem gl_W_ne {nd : Nat} {made : K → IArgs T GA → G T → SepProp} {a : IArgs T GA}
    (h : EntOK T (P0 T nd made) a) : Nonempty (GlW T a) := by
  obtain ⟨hin, -, ⟨⟨hdr, mw, cw, rs, hS, hm⟩, rw, hrw, hl, hs, hc, hsl, -, hms, hsa, hma⟩, hacc⟩ := gl_ent T h
  obtain ⟨-, -, -, -, -, hfit⟩ := gl_rdFits hsl (gl_nslots_lt hin)
  obtain ⟨sw, hsw, hswl, hj⟩ := hsl
  have hrd : RdOK (rw.getD 1 0#64) (24 * a.a.rd.slots.length) := by
    have := gl_inRO_rd hsw hacc
    rwa [hswl, ← Nat.mul_assoc] at this
  obtain ⟨msw, hmsw⟩ := gl_GMs_words hms
  exact ⟨⟨hdr, mw, cw, rs, rw, sw, hS, hm, hrw, hl, hs, hc, hsa, hma, hsw, hswl,
    fun j hj' => ⟨(hj j hj').1, (hj j hj').2.1, (hj j hj').2.2.1, (hj j hj').2.2.2.1⟩, hrd, hfit, hms,
    fun j hj' => (hj j hj').2.2.2.2.2, msw, hmsw⟩⟩

variable {T}

/-- The payload addresses of the SLOT array fit RD. -/
theorem gl_W_fits {a : IArgs T GA} (W : GlW T a) (hin : GenIn a.a.toGenA) :
    G4T.MinorSlot.RdFits a.a.rd (gl_Ps W.sw a.a.rd.slots.length) :=
  ⟨by simp [gl_Ps], gl_nslots_lt hin, W.fits⟩

/-! ### r_mc / r_cc -/

/-- **r_mc/r_cc's `xcells`**: RD's view (`RdRO` at `rdA`, `slotsA`, `RD_RECCLS`, the SLOT array's payload
addresses) in the lent cells, its access facts, the class count a u32. -/
theorem gl_mccc_xcells (nd : Nat) (made : K → IArgs T GA → G T → SepProp) (a : IArgs T GA) :
    EntOK T (P0 T nd made) a → ∃ (RC : BitVec 64) (Ps : List (BitVec 64)) (X : SepProp),
      (P0 T nd made).sig.xcells a.a = G4T.MinorSlot.RdRO a.a.rdA a.a.rd (nCls T a) a.a.slotsA RC Ps ∗ X ∧
      G4T.MinorSlot.RdFits a.a.rd Ps ∧ nCls T a < 2 ^ 32 ∧ RdOK a.a.rdA 8 ∧
      RdOK a.a.slotsA (24 * nSlots T a) := by
  intro h
  obtain ⟨hin, -, -, hacc⟩ := gl_ent T h
  obtain ⟨W⟩ := gl_W_ne T h
  refine ⟨W.rw.getD 2 0#64, gl_Ps W.sw a.a.rd.slots.length,
    ((a.a.wR + 24#64) ↦₆₄ᵣ W.rw.getD 3 0#64) ∗ (genSig nd).xcells a.a.toGenA, ?_, gl_W_fits W hin,
    gl_ncls_lt hin, fun j hj => gl_rd_rd hin hacc j (by omega), ?_⟩
  · rw [W.slotsA]
    exact gl_xc_rdro (x := a.a.toGenA) nd W.rdIn W.rdLen W.rdS W.rdC W.swIn W.swLen W.swF
  · rw [W.slotsA]; exact W.swRd

/-! ### r_ft: its fields that do not depend on `made`, at the words `W` -/

/-- **`mw`, `X0`, `xc_mw`** (`X0` = the lent cells). -/
theorem gl_ft_xc_mw (nd : Nat) (made : K → IArgs T GA → G T → SepProp) {a : IArgs T GA} (W : GlW T a) :
    (P0 T nd made).sig.xcells a.a = (a.a.membA ↦₆₄ᵣ* W.mw) ∗ (P0 T nd made).sig.xcells a.a := by
  rw [W.membA]; exact gl_xc_rec (x := a.a.toGenA) nd W.shape.mwIn

/-- **`mw_rd`**. -/
theorem gl_ft_mw_rd {a : IArgs T GA} (W : GlW T a) (hacc : ROAcc a.a.R) : RdOK a.a.membA (8 * W.mw.length) := by
  rw [W.membA]; exact gl_inRO_rd W.shape.mwIn hacc

/-- **`mw_ty`**. -/
theorem gl_ft_mw_ty {a : IArgs T GA} (W : GlW T a) : MsTypes a.a.p W.mw := gl_mw_types W.shape

/-- **`X1`, `xc_rd`** (`X1` = `RD_RECCLS`, `RD_MS` and the lent cells). -/
theorem gl_ft_xc_rd (nd : Nat) (made : K → IArgs T GA → G T → SepProp) {a : IArgs T GA} (W : GlW T a) :
    (P0 T nd made).sig.xcells a.a = (((a.a.rdA ↦₃₂ᵣ BitVec.ofNat 32 (nSlots T a)) ∗
      ((a.a.rdA + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 (nCls T a)) ∗ ((a.a.rdA + 8#64) ↦₆₄ᵣ a.a.slotsA)) ∗
      (((a.a.wR + 16#64) ↦₆₄ᵣ W.rw.getD 2 0#64) ∗ ((a.a.wR + 24#64) ↦₆₄ᵣ W.rw.getD 3 0#64) ∗
        (P0 T nd made).sig.xcells a.a)) := by
  rw [W.slotsA]; exact gl_xc_rd (x := a.a.toGenA) nd W.rdIn W.rdLen W.rdS W.rdC

/-- **`rd_rd`, `nslots_lt`, `ncls_lt`**. -/
theorem gl_ft_counts {nd : Nat} {made : K → IArgs T GA → G T → SepProp} {a : IArgs T GA}
    (h : EntOK T (P0 T nd made) a) : RdOK a.a.rdA 16 ∧ nSlots T a < 2 ^ 32 ∧ nCls T a < 2 ^ 32 := by
  obtain ⟨hin, -, -, hacc⟩ := gl_ent T h
  exact ⟨fun j hj => gl_rd_rd hin hacc j (by omega), gl_nslots_lt hin, gl_ncls_lt hin⟩

/-- **`needN`, `needC`**: a callee whose `need` is at most `nd`. -/
theorem gl_ft_need {α β : Type} (nd : Nat) (made : K → IArgs T GA → G T → SepProp) (s : ISig α β)
    (hs : s.need ≤ nd) : 128 + s.need ≤ (P0 T nd made).sig.need := by
  show 128 + s.need ≤ nd + 128; omega

/-- **`xN`**: `ib_classes_nfs`' ghost at the words, formerTys at `f`. -/
def gl_xN {a : IArgs T GA} (W : GlW T a) (f : BitVec 64) : G4.P3.ClassesNfs.Args :=
  gl_nfsA a.a.toGenA W.hdr W.mw a.a.msA f W.msw

/-- **`mN_eq`** (`mN` = `ClassesNfs.model T`). -/
theorem gl_ft_mN_eq {a : IArgs T GA} (W : GlW T a) (f : BitVec 64) :
    ConLecheX86.F2.Prove.F11.G4.P3.ClassesNfs.model T (gl_xN W f) a.fe =
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (a.a.p.formers.map (·.type)) a.a.tbl a.a.ms := rfl

/-- **`viewN`** (`sN` = `ClassesNfs.sig n`). -/
theorem gl_ft_viewN (n : Nat) {a : IArgs T GA} (W : GlW T a) (f : BitVec 64) (v : List TargetMajor) :
    (G4.P3.ClassesNfs.sig n).view (gl_xN W f) a.fe v = a.fe := rfl

/-- **`regsN`**. -/
theorem gl_ft_regsN (n nd : Nat) (made : K → IArgs T GA → G T → SepProp) {a : IArgs T GA} (W : GlW T a) :
    ∀ (g : G T) (t : MachineData), g.j = kM T a → EntOK T (P0 T nd made) a → a.σ.store.Ext g.σ.store →
      t.regs.rdi.toBitVec = a.a.pa → t.regs.rsi.toBitVec = g.w.getD 4 0#64 → t.regs.rdx.toBitVec = a.a.tblA →
      t.regs.rcx.toBitVec = a.a.ntbl → t.regs.r8.toBitVec = a.a.rdA →
      (G4.P3.ClassesNfs.sig n).regs g.σ (gl_xN W (g.w.getD 4 0#64)) t := by
  intro g t _ he hx h1 h2 h3 h4 h5
  obtain ⟨hin, hl, -, -⟩ := gl_ent T he
  exact gl_nfs_regs n hin (gm_GenLive_ext hx hl) W.shape W.mswF.1 h1 h2 h3 h4 h5

/-- **`xaccN`**. -/
theorem gl_ft_xaccN (n nd : Nat) (made : K → IArgs T GA → G T → SepProp) {a : IArgs T GA} (W : GlW T a) :
    ∀ g : G T, g.j = kM T a → EntOK T (P0 T nd made) a →
      (G4.P3.ClassesNfs.sig n).xacc (gl_xN W (g.w.getD 4 0#64)) := by
  intro g _ he
  obtain ⟨hin, -, -, hacc⟩ := gl_ent T he
  exact gl_nfs_acc n hin hacc W.hdr W.mw a.a.msA _ W.msw

/-- **`xC`**: `ib_classes_ctors`' ghost at the words (RD's `RD_SLOTS`, `RD_RECCLS`, the SLOT array's payload
addresses), formerTys at `f`, MS' `v` at `A`. -/
def gl_xC {a : IArgs T GA} (W : GlW T a) (f : BitVec 64) (v : List TargetMajor) (A : BitVec 64) :
    G4T.ClassesCtors.Cc :=
  gl_ccA a.a.toGenA W.hdr W.mw (W.rw.getD 1 0#64) (W.rw.getD 2 0#64) (gl_Ps W.sw a.a.rd.slots.length) f v A

/-- **`mC_eq`** (`mC` = `classesCtorsC`'s model). -/
theorem gl_ft_mC_eq {a : IArgs T GA} (W : GlW T a) (f : BitVec 64) (v : List TargetMajor) (A : BitVec 64) :
    (fun (y : G4T.ClassesCtors.Cc) (fe : EnvV) =>
        @classesCtorsF2 RState T.I y.mode fe y.p y.formerTys y.rd y.ms 0 y.ms) (gl_xC W f v A) a.fe =
      @classesCtorsF2 RState T.I a.a.mode a.fe a.a.p (a.a.p.formers.map (·.type)) a.a.rd v 0 v := rfl

/-- **`viewC`** (`sC` = `ccSig n`). -/
theorem gl_ft_viewC (n : Nat) {a : IArgs T GA} (W : GlW T a) (f : BitVec 64) (v : List TargetMajor)
    (A : BitVec 64) (u : List (List ClassCtor)) : (G4T.ClassesCtors.ccSig n).view (gl_xC W f v A) a.fe u = a.fe :=
  rfl

theorem gl_ft_regsC (n nd : Nat) (made : K → IArgs T GA → G T → SepProp) {a : IArgs T GA} (W : GlW T a) :
    ∀ (g : G T) (v : List TargetMajor) (σ1 : RState) (t : MachineData) (A : BitVec 64), g.j = kM T a →
      EntOK T (P0 T nd made) a → a.σ.store.Ext g.σ.store → g.σ.store.Ext σ1.store →
      @classesNfsF2 RState T.I a.a.mode a.fe a.a.p (a.a.p.formers.map (·.type)) a.a.tbl a.a.ms g.σ = .ok (v, σ1) →
      t.regs.rdi.toBitVec = a.a.pa → t.regs.rsi.toBitVec = g.w.getD 4 0#64 → t.regs.rdx.toBitVec = a.a.rdA →
      t.regs.rcx.toBitVec = A → t.regs.r8.toBitVec.toNat = nCls T a →
      (G4T.ClassesCtors.ccSig n).regs σ1 (gl_xC W (g.w.getD 4 0#64) v A) t := by
  intro g v σ1 t A _ he hx hx1 hn h1 h2 h3 h4 h5
  obtain ⟨hin, hl, -, -⟩ := gl_ent T he
  exact gl_cc_regs n hin (gm_GenLive_ext hx1 (gm_GenLive_ext hx hl)) W.shape (gl_W_fits W hin) hn h1 h2 h3 h4 h5

/-- **`xaccC`** (`ccSig` asks no access facts). -/
theorem gl_ft_xaccC (n : Nat) {a : IArgs T GA} (W : GlW T a) (f : BitVec 64) (v : List TargetMajor)
    (A : BitVec 64) : (G4T.ClassesCtors.ccSig n).xacc (gl_xC W f v A) := trivial

end Inst

omit [XHost] in
/-- Every heap of `P` holds a writable byte at `p`. -/
def gl_RwAt (P : SepProp) (p : BitVec 64) : Prop := ∀ h, P.holds h → ∃ b, h.phys p = some (.rw b)

omit [XHost] in
theorem gl_RwAt_sep_left {P Q : SepProp} {p : BitVec 64} (hP : gl_RwAt P p) : gl_RwAt (P ∗ Q) p := by
  rintro _ ⟨h1, h2, -, rfl, hp, -⟩
  obtain ⟨b, hb⟩ := hP h1 hp
  refine ⟨b, ?_⟩
  show (h1.phys p).or (h2.phys p) = _
  rw [hb]; rfl

omit [XHost] in
theorem gl_RwAt_pt8 (a : BitVec 64) (v : BitVec 8) {p : BitVec 64} (hp : p = a) : gl_RwAt (pointsTo8 a v) p := by
  intro h hh
  have e : h = Heap.singleton a v := hh
  subst e
  exact ⟨v, by simp [Heap.singleton, hp]⟩

theorem gl_roPlain_hs (L : BitVec 64) (hs : List Handle) : ROPlain (HsRO L hs) :=
  ROPlain.sepExists fun vs => (ROPlain.pure _).sepConj (gl_roPlain_w32 L vs)

omit [XHost] in
theorem gl_RwAt_pt64 (a v : BitVec 64) : gl_RwAt (a ↦₆₄ v) a :=
  gl_RwAt_sep_left (gl_RwAt_pt8 (a + 0#64) _ (BitVec.add_zero a).symm)

omit [XHost] in
/-- Two parts that own the same byte: no heap. -/
theorem gl_rw_rw_nogo {P Q : SepProp} {p : BitVec 64} (hP : gl_RwAt P p) (hQ : gl_RwAt Q p) :
    ∀ h, ¬ (P ∗ Q).holds h := by
  rintro _ ⟨h1, h2, hd, rfl, hp, hq⟩
  obtain ⟨b1, e1⟩ := hP h1 hp
  obtain ⟨b2, e2⟩ := hQ h2 hq
  rcases hd.1 p with h | h | ⟨c, h, -⟩
  · rw [e1] at h; cases h
  · rw [e2] at h; cases h
  · rw [e1] at h; cases h

/-- Read access to `k + m` bytes at `a` gives it to the last `m` bytes. -/
theorem gl_rdOK_shift {a : BitVec 64} {k m : Nat} (h : RdOK a (k + m)) : RdOK (a + BitVec.ofNat 64 k) m := by
  intro j hj
  have := h (k + j) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  exact this

theorem gl_rdOK_le {a : BitVec 64} {k m : Nat} (h : RdOK a m) (hk : k ≤ m) : RdOK a k :=
  fun j hj => h j (by omega)

/-- The NFS address words of a class sit at the end of its `8 n`-byte block. -/
theorem gl_rdOK_at {q T : BitVec 64} {n e : Nat} (h : RdOK q (8 * n)) (he : e ≤ n)
    (hT : T.toNat = q.toNat + 8 * (n - e)) : RdOK T (8 * e) := by
  intro j hj
  rw [hT]
  have := h (8 * (n - e) + j) (by omega)
  rwa [← Nat.add_assoc] at this

omit [XHost] in
/-- A read-only assertion lends itself. -/
theorem gl_lends_self {P : SepProp} (hP : ROPlain P) : Lends P P := by
  intro h hh
  obtain ⟨hc, hm⟩ := hP h hh
  refine ⟨h, Heap.empty, Heap.disjoint_empty h, (Heap.union_empty h).symm, ⟨fun a c ha => ?_, hm⟩, h, hh,
    ⟨fun a c ha => ?_, hm⟩⟩
  · obtain ⟨b, rfl⟩ := hc a c ha; exact Or.inr ⟨b, rfl⟩
  · obtain ⟨b, rfl⟩ := hc a c ha; rw [Lend.roImage_phys, ha]

theorem gl_roPlain_nfsRO (a : BitVec 64) (e : NestCtorNf) : ROPlain (NfsRO a e) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (gl_roPlain_hs _ _))

theorem gl_roPlain_nfsCells : ∀ (as : List (BitVec 64)) (es : List NestCtorNf), ROPlain (nfsCellsRO as es)
  | [], _ => by unfold nfsCellsRO; exact ROPlain.emp
  | _ :: _, [] => by unfold nfsCellsRO; exact ROPlain.emp
  | a :: as, e :: es => by
    unfold nfsCellsRO; exact (gl_roPlain_nfsRO a e).sepConj (gl_roPlain_nfsCells as es)

theorem gl_roPlain_cs (C : BitVec 64) (cs : List (CValH × Nat)) : ROPlain (CsRO C cs) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

omit [XHost] in
/-- An owned u32 run lends its read-only run. -/
theorem gl_lends_w32 : ∀ (a : BitVec 64) (vs : List (BitVec 32)),
    Lends (X86WP.Heap.pointsToWords32 a vs) (a ↦₃₂ᵣ* vs)
  | a, [] => by
    rw [X86WP.Heap.pointsToWords32_nil, ConLecheX86.Prove.F9.pointsToWords32RO_nil]; exact Lends.emp
  | a, v :: vs => by
    rw [X86WP.Heap.pointsToWords32_cons, ConLecheX86.Prove.F9.pointsToWords32RO_cons]
    exact Lends.sepConj (Lends.pointsTo32 a v) (gl_lends_w32 _ vs)

/-- **formerTys lent**: an owned u32 run lends its `HsRO` view. -/
theorem gl_lends_hs (a : BitVec 64) (vs : List (BitVec 32)) (hs : List Handle) (hm : vs.map BitVec.toNat = hs)
    (hr : RdOK a (4 * vs.length)) : Lends (X86WP.Heap.pointsToWords32 a vs) (HsRO a hs) :=
  Lends.mono (gl_lends_w32 a vs) (entails_trans (pure_intro ⟨hm, hr⟩) (sepExists_intro (P := fun vs =>
    ⌜vs.map BitVec.toNat = hs ∧ RdOK a (4 * vs.length)⌝ ∗ (a ↦₃₂ᵣ* vs)) vs))

variable {tas : List (BitVec 64)} {tbl : List NestCtorNf}

/-- An NFS block made by `ib_target_major_nfs` lends its address words and cells (`NfsTblRO`); the owned prefix
stays with the caller. -/
theorem gl_lends_nfsMade {q T : BitVec 64} {n : Nat} {es : List NestCtorNf}
    (hT : T.toNat = q.toNat + 8 * (n - es.length) → RdOK T (8 * es.length)) :
    Lends (NfsMadeR q n T es tas tbl) (NfsTblRO T es) := by
  unfold NfsMadeR NfsTblRO
  refine Lends.mono (Lends.sepExists fun as' => Lends.sepConj (Lends.pure _) (Lends.sepConj (Lends.keep _)
    (Lends.sepConj (Lends.pointsToWords64 T as') (gl_lends_self (gl_roPlain_nfsCells as' es))))) ?_
  refine sepExists_elim fun as' => pure_elim fun ⟨h1, h2, _⟩ => ?_
  refine entails_trans ?_ (sepExists_intro as')
  rw [emp_sepConj]
  exact pure_intro ⟨h2, by rw [h2]; exact hT h1⟩

/-- **A TMAJ made lends its `TmajRO` view.** -/
theorem gl_lends_tmaj {A q : BitVec 64} {n : Nat} {M : TargetMajor} {tm0 : List (BitVec 64)} (hA : RdOK A 64)
    (hq : ∀ T : BitVec 64, T.toNat = q.toNat + 8 * (n - M.nfs.length) → RdOK T (8 * M.nfs.length)) :
    Lends (TmajMadeR A M tm0 q n tas tbl) (TmajRO A M) := by
  unfold TmajMadeR TmajRO
  refine Lends.sepExists fun tm => ?_
  unfold TmajROw
  refine Lends.mono (Lends.sepConj (Lends.pure _) (Lends.sepConj (Lends.pointsToWords64 A tm)
    (Lends.sepConj (gl_lends_self (gl_roPlain_hs _ _)) (Lends.sepConj (gl_lends_self (gl_roPlain_hs _ _))
      (Lends.sepConj (gl_lends_self (gl_roPlain_cs _ _)) (gl_lends_nfsMade (hq _))))))) ?_
  exact pure_elim fun h => pure_intro ⟨h.1, hA⟩

/-- **MS' lent**: an MS made by `ib_classes_nfs` (TMAJ at `A`, NFS blocks of `8 n` bytes from `q`) lends its
`msRO` view, given read access to both runs and every class's NFS list at most `n` long. -/
theorem gl_lends_ms : ∀ (A q : BitVec 64) (n : Nat) (ms : List TargetMajor) (msw : List (List (BitVec 64))),
    RdOK A (64 * ms.length) → RdOK q (8 * n * ms.length) → (∀ M ∈ ms, M.nfs.length ≤ n) →
      Lends (msMadeR tas tbl A q n ms msw) (msRO A ms)
  | _, _, _, [], _, _, _, _ => by unfold msMadeR msRO; exact Lends.emp
  | _, _, _, _ :: _, [], _, _, _ => by unfold msMadeR; exact fun h hh => by obtain ⟨-, hf⟩ := hh; exact hf.elim
  | A, q, n, M :: ms, tm0 :: msw, hA, hq, hn => by
    unfold msMadeR msRO
    have hA' : RdOK A (64 + 64 * ms.length) := by
      have e : 64 * (M :: ms).length = 64 + 64 * ms.length := by simp; omega
      rwa [e] at hA
    have hq' : RdOK q (8 * n + 8 * n * ms.length) := by
      have e : 8 * n * (M :: ms).length = 8 * n + 8 * n * ms.length := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega
      rwa [e] at hq
    refine Lends.sepConj (gl_lends_tmaj (gl_rdOK_le hA' (by omega)) fun T hT =>
      gl_rdOK_at (gl_rdOK_le hq' (by omega)) (hn M (by simp)) hT) ?_
    exact gl_lends_ms _ _ n ms msw (gl_rdOK_shift hA') (gl_rdOK_shift hq') fun M' hM => hn M' (by simp [hM])

/-- **MS' lent, from write access** to its room `[A, A + 64 k + 8 n k)` (`madeC`'s `msPart` form: the TMAJ, then
the NFS blocks at `A + 64 k`). -/
theorem gl_lends_msW {A : BitVec 64} {n k : Nat} {ms : List TargetMajor} (msw : List (List (BitVec 64)))
    (hlen : ms.length = k) (hw : WrOK A (64 * k + 8 * n * k)) (hn : ∀ M ∈ ms, M.nfs.length ≤ n) :
    Lends (msMadeR tas tbl A (A + BitVec.ofNat 64 (64 * k)) n ms msw) (msRO A ms) := by
  have hr := RdOK.of_wr hw
  subst hlen
  exact gl_lends_ms A _ n ms msw (gl_rdOK_le hr (by omega)) (gl_rdOK_shift hr) hn

theorem gl_roPlain_csL (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    ROPlain (CsRO C cs Loc) :=
  ROPlain.sepExists fun _ => (ROPlain.pure _).sepConj (ROPlain.pointsToWords64RO _ _)

/-- A CS array placed by `Loc` is one placed by nothing. -/
theorem gl_cs_weaken (C : BitVec 64) (cs : List (CValH × Nat)) (Loc : BitVec 64 → List Handle → Prop) :
    CsRO C cs Loc ⊢ CsRO C cs := by
  unfold CsRO
  refine sepExists_elim fun cw => pure_elim fun ⟨h1, _, h3⟩ => ?_
  refine entails_trans ?_ (sepExists_intro cw)
  exact pure_intro ⟨h1, fun _ _ => trivial, h3⟩

theorem gl_cs_loc {R : RO} {R32 : RO32} {C : BitVec 64} {cs : List (CValH × Nat)} {cw0 : List (BitVec 64)}
    {Loc : BitVec 64 → List Handle → Prop} (hin : InRO R C cw0) (hrep : CsRep cs cw0) (hloc : CsLps Loc cs cw0) :
    (ROCells R ∗ ROCells32 R32) ∗ CsRO C cs ⊢ (ROCells R ∗ ROCells32 R32) ∗ CsRO C cs Loc := by
  intro h hh
  obtain ⟨h1, h2, hd, rfl, hR, hcs⟩ := hh
  unfold CsRO at hcs
  obtain ⟨cw, hcw⟩ := hcs
  simp only [pure_sepConj] at hcw
  obtain ⟨⟨hrep', -, hrd⟩, hw⟩ := hcw
  have hl : cw.length = cw0.length := by rw [hrep'.1, hrep.1]
  have hcd : ∀ b, Heap.CellDisjoint (h2.phys b) (h1.phys b) := fun b => by
    rcases hd.1 b with h0 | h0 | ⟨c, hc1, hc2⟩
    · exact Or.inr (Or.inl h0)
    · exact Or.inl h0
    · exact Or.inr (Or.inr ⟨c, hc2, hc1⟩)
  have he : cw = cw0 := gl_coh_words hin hl hw hR hcd
  rw [← he] at hloc
  refine ⟨h1, h2, hd, rfl, hR, ?_⟩
  unfold CsRO
  exact ⟨cw, by simp only [pure_sepConj]; exact ⟨⟨hrep', hloc, hrd⟩, hw⟩⟩

/-- **A TMAJ made, its CS array placed by `Loc`** (P3Spec's `TmajMade` with `CsRO`'s place `Loc`). -/
def gl_TmajMadeL (tas : List (BitVec 64)) (tbl : List NestCtorNf) (Loc : BitVec 64 → List Handle → Prop) (A : BitVec 64) (M : TargetMajor)
    (tm0 : List (BitVec 64)) (q : BitVec 64) (n : Nat) : SepProp :=
  ∃∗ tm : List (BitVec 64), ⌜TmOK M tm ∧ G4.P3.TmKept tm0 tm⌝ ∗ (A ↦₆₄* tm) ∗ HsRO (tmDs tm) M.ds ∗
    HsRO (tmPfvs tm) M.pfvs ∗ CsRO (tmCtors tm) M.ctors Loc ∗ NfsMadeR q n (tmNfs tm) M.nfs tas tbl

/-- **An MS made, class `M`'s CS array placed by `Loc M`** (P3Spec's `msMade`). -/
def gl_msMadeL (tas : List (BitVec 64)) (tbl : List NestCtorNf) (Loc : TargetMajor → BitVec 64 → List Handle → Prop) :
    BitVec 64 → BitVec 64 → Nat → List TargetMajor → List (List (BitVec 64)) → SepProp
  | _, _, _, [], _ => emp
  | A, q, n, M :: ms, tm0 :: msw =>
    gl_TmajMadeL tas tbl (Loc M) A M tm0 q n ∗ gl_msMadeL tas tbl Loc (A + 64#64) (q + BitVec.ofNat 64 (8 * n)) n ms msw
  | _, _, _, _ :: _, [] => ⌜False⌝

theorem gl_tmajL_weaken (Loc : BitVec 64 → List Handle → Prop) (A : BitVec 64) (M : TargetMajor)
    (tm0 : List (BitVec 64)) (q : BitVec 64) (n : Nat) :
    gl_TmajMadeL tas tbl Loc A M tm0 q n ⊢ TmajMadeR A M tm0 q n tas tbl := by
  unfold gl_TmajMadeL TmajMadeR
  refine sepExists_elim fun tm => entails_trans ?_ (sepExists_intro tm)
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (gl_cs_weaken _ _ _)))))

/-- **The placed MS is P3Spec's `msMade`.** -/
theorem gl_msL_weaken (Loc : TargetMajor → BitVec 64 → List Handle → Prop) :
    ∀ (A q : BitVec 64) (n : Nat) (ms : List TargetMajor) (msw : List (List (BitVec 64))),
      gl_msMadeL tas tbl Loc A q n ms msw ⊢ msMadeR tas tbl A q n ms msw
  | _, _, _, [], _ => by unfold gl_msMadeL msMadeR; exact fun _ hh => hh
  | _, _, _, _ :: _, [] => by unfold gl_msMadeL msMadeR; exact fun _ hh => hh
  | A, q, n, M :: ms, tm0 :: msw => by
    unfold gl_msMadeL msMadeR
    exact sepConj_mono (gl_tmajL_weaken _ _ _ _ _ _) (gl_msL_weaken Loc _ _ n ms msw)

/-- **A placed TMAJ made lends its placed `TmajRO` view.** -/
theorem gl_lends_tmajL {A q : BitVec 64} {n : Nat} {M : TargetMajor} {tm0 : List (BitVec 64)}
    (Loc : BitVec 64 → List Handle → Prop) (hA : RdOK A 64)
    (hq : ∀ T : BitVec 64, T.toNat = q.toNat + 8 * (n - M.nfs.length) → RdOK T (8 * M.nfs.length)) :
    Lends (gl_TmajMadeL tas tbl Loc A M tm0 q n) (TmajRO A M Loc) := by
  unfold gl_TmajMadeL TmajRO
  refine Lends.sepExists fun tm => ?_
  unfold TmajROw
  refine Lends.mono (Lends.sepConj (Lends.pure _) (Lends.sepConj (Lends.pointsToWords64 A tm)
    (Lends.sepConj (gl_lends_self (gl_roPlain_hs _ _)) (Lends.sepConj (gl_lends_self (gl_roPlain_hs _ _))
      (Lends.sepConj (gl_lends_self (gl_roPlain_csL _ _ _)) (gl_lends_nfsMade (hq _))))))) ?_
  exact pure_elim fun h => pure_intro ⟨h.1, hA⟩

theorem gl_lends_msLc (E : ConLecheX86.Prove.Env.EnvImg) :
    ∀ (A q : BitVec 64) (n : Nat) (ms : List TargetMajor) (msw : List (List (BitVec 64))),
    RdOK A (64 * ms.length) → RdOK q (8 * n * ms.length) → (∀ M ∈ ms, M.nfs.length ≤ n) →
      Lends (gl_msMadeL tas tbl (G4T.LocOf E) A q n ms msw) (G4T.msROc E A ms)
  | _, _, _, [], _, _, _, _ => by unfold gl_msMadeL G4T.msROc; exact Lends.emp
  | _, _, _, _ :: _, [], _, _, _ => by
    unfold gl_msMadeL; exact fun h hh => by obtain ⟨-, hf⟩ := hh; exact hf.elim
  | A, q, n, M :: ms, tm0 :: msw, hA, hq, hn => by
    unfold gl_msMadeL G4T.msROc
    have hA' : RdOK A (64 + 64 * ms.length) := by
      have e : 64 * (M :: ms).length = 64 + 64 * ms.length := by simp; omega
      rwa [e] at hA
    have hq' : RdOK q (8 * n + 8 * n * ms.length) := by
      have e : 8 * n * (M :: ms).length = 8 * n + 8 * n * ms.length := by
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega
      rwa [e] at hq
    refine Lends.sepConj (gl_lends_tmajL (G4T.LocOf E M) (gl_rdOK_le hA' (by omega)) fun T hT =>
      gl_rdOK_at (gl_rdOK_le hq' (by omega)) (hn M (by simp)) hT) ?_
    exact gl_lends_msLc E _ _ n ms msw (gl_rdOK_shift hA') (gl_rdOK_shift hq') fun M' hM => hn M' (by simp [hM])

/-- **MS' placed by `LocOf E` lent, from write access** to its room (`gl_lends_msW` at the place `LocOf E`). -/
theorem gl_lends_msWLc (E : ConLecheX86.Prove.Env.EnvImg) {A : BitVec 64} {n k : Nat} {ms : List TargetMajor}
    (msw : List (List (BitVec 64))) (hlen : ms.length = k) (hw : WrOK A (64 * k + 8 * n * k))
    (hn : ∀ M ∈ ms, M.nfs.length ≤ n) :
    Lends (gl_msMadeL tas tbl (G4T.LocOf E) A (A + BitVec.ofNat 64 (64 * k)) n ms msw) (G4T.msROc E A ms) := by
  have hr := RdOK.of_wr hw
  subst hlen
  exact gl_lends_msLc E A _ n ms msw (gl_rdOK_le hr (by omega)) (gl_rdOK_shift hr) hn

/-- **The chunks' CS words of an MS's classes, placed**: TMAJ `c`'s words `msw[c]` name a run `cw` of the chunks at
their `TMAJ_CTORS`, the CS words of class `c`, placed by `Loc ms[c]`. -/
def gl_CsAt (R : RO) (Loc : TargetMajor → BitVec 64 → List Handle → Prop) (ms : List TargetMajor)
    (msw : List (List (BitVec 64))) : Prop :=
  ∀ c (hc : c < ms.length) (hc' : c < msw.length), ∃ cw, InRO R (tmCtors msw[c]) cw ∧ CsRep ms[c].ctors cw ∧
    CsLps (Loc ms[c]) ms[c].ctors cw

omit [XHost] in
theorem gl_CsAt_cons {R : RO} {Loc : TargetMajor → BitVec 64 → List Handle → Prop} {M : TargetMajor}
    {ms : List TargetMajor} {tm : List (BitVec 64)} {msw : List (List (BitVec 64))}
    (h : gl_CsAt R Loc (M :: ms) (tm :: msw)) :
    (∃ cw, InRO R (tmCtors tm) cw ∧ CsRep M.ctors cw ∧ CsLps (Loc M) M.ctors cw) ∧ gl_CsAt R Loc ms msw :=
  ⟨h 0 (by simp) (by simp), fun c h1 h2 => h (c + 1) (by simp; omega) (by simp; omega)⟩

omit [XHost] in
theorem gl_frame5 (B W H1 H2 C N : SepProp) : B ∗ (W ∗ H1 ∗ H2 ∗ C ∗ N) = W ∗ H1 ∗ H2 ∗ (B ∗ C) ∗ N := by
  ac_rfl

omit [XHost] in
theorem gl_swapL (B T M : SepProp) : B ∗ (T ∗ M) = (B ∗ T) ∗ M := by ac_rfl

omit [XHost] in
theorem gl_swapM (B T M : SepProp) : (B ∗ T) ∗ M = T ∗ (B ∗ M) := by ac_rfl

omit [XHost] in
theorem gl_swapR (B T M : SepProp) : T ∗ (B ∗ M) = B ∗ (T ∗ M) := by ac_rfl

/-- **A TMAJ made, beside the chunks, with its CS array placed** as the chunks' CS words of its input words. -/
theorem gl_tmaj_loc {R : RO} {R32 : RO32} {Loc : BitVec 64 → List Handle → Prop} {A q : BitVec 64} {n : Nat}
    {M : TargetMajor} {tm0 cw0 : List (BitVec 64)} (hin : InRO R (tmCtors tm0) cw0) (hrep : CsRep M.ctors cw0)
    (hloc : CsLps Loc M.ctors cw0) :
    (ROCells R ∗ ROCells32 R32) ∗ TmajMadeR A M tm0 q n tas tbl ⊢
      (ROCells R ∗ ROCells32 R32) ∗ gl_TmajMadeL tas tbl Loc A M tm0 q n := by
  unfold TmajMadeR gl_TmajMadeL
  rw [sepConj_sepExists, sepConj_sepExists]
  refine sepExists_elim fun tm => entails_trans ?_ (sepExists_intro tm)
  rw [sepConj_pure_left_comm, sepConj_pure_left_comm]
  refine pure_elim fun hφ => entails_trans ?_ (pure_intro hφ)
  have hc : tmCtors tm = tmCtors tm0 := hφ.2.1 4 (by decide) (by decide)
  rw [gl_frame5, gl_frame5, hc]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (gl_cs_loc hin hrep hloc))))

/-- **MS' made, beside the chunks, with its CS arrays placed** (`gl_CsAt`). -/
theorem gl_ms_loc {R : RO} {R32 : RO32} (Loc : TargetMajor → BitVec 64 → List Handle → Prop) :
    ∀ (A q : BitVec 64) (n : Nat) (ms : List TargetMajor) (msw : List (List (BitVec 64))), gl_CsAt R Loc ms msw →
      (ROCells R ∗ ROCells32 R32) ∗ msMadeR tas tbl A q n ms msw ⊢
        (ROCells R ∗ ROCells32 R32) ∗ gl_msMadeL tas tbl Loc A q n ms msw
  | _, _, _, [], _, _ => by unfold msMadeR gl_msMadeL; exact fun _ hh => hh
  | _, _, _, _ :: _, [], _ => by unfold msMadeR gl_msMadeL; exact fun _ hh => hh
  | A, q, n, M :: ms, tm0 :: msw, h => by
    unfold msMadeR gl_msMadeL
    obtain ⟨⟨cw0, hin, hrep, hloc⟩, h'⟩ := gl_CsAt_cons h
    refine entails_trans (Entails.of_eq (gl_swapL _ _ _)) ?_
    refine entails_trans (sepConj_mono_left (gl_tmaj_loc (A := A) (q := q) (n := n) (M := M) hin hrep hloc)) ?_
    refine entails_trans (Entails.of_eq (gl_swapM _ _ _)) ?_
    refine entails_trans (sepConj_mono_right (gl_ms_loc Loc _ _ n ms msw h')) ?_
    exact Entails.of_eq (gl_swapR _ _ _)

theorem gl_roPlain_shape (pA : BitVec 64) (hdr mw : List (BitVec 64)) : ROPlain (G4T.ShapeRO pA hdr mw) := by
  unfold G4T.ShapeRO
  exact (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (ROPlain.pointsToWords64RO _ _))

theorem gl_roPlain_tbl (T : BitVec 64) (es : List NestCtorNf) : ROPlain (NfsTblRO T es) :=
  ROPlain.sepExists fun as => (ROPlain.pure _).sepConj
    ((ROPlain.pointsToWords64RO _ _).sepConj (gl_roPlain_nfsCells as es))

theorem gl_roPlain_tblW (T : BitVec 64) (as : List (BitVec 64)) (es : List NestCtorNf) :
    ROPlain (gl_tblW T as es) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj (gl_roPlain_nfsCells as es))

/-- **`xcells` gives a copy** of records of the chunks. -/
theorem gl_xc_lend (nd : Nat) {x : GenA} {P : SepProp} (hP : gl_Cp x.R x.R32 P) :
    (genSig nd).xcells x ⊢ P ∗ (genSig nd).xcells x := by
  show ROCells x.R ∗ ROCells32 x.R32 ∗ x.b.cells ⊢ P ∗ (ROCells x.R ∗ ROCells32 x.R32 ∗ x.b.cells)
  rw [← sepConj_assoc (ROCells x.R)]
  exact entails_trans (sepConj_mono_left hP) (Entails.of_eq (by ac_rfl))

/-- **`xcells` takes back** read-only cells that lie in the chunks. -/
theorem gl_xc_back (nd : Nat) {x : GenA} {P : SepProp} (hP : gl_InDom x.R x.R32 P) :
    P ∗ (genSig nd).xcells x ⊢ (genSig nd).xcells x := by
  show P ∗ (ROCells x.R ∗ ROCells32 x.R32 ∗ x.b.cells) ⊢ ROCells x.R ∗ ROCells32 x.R32 ∗ x.b.cells
  rw [← sepConj_assoc (ROCells x.R)]
  exact gl_absorb_xc hP

omit [XHost] in
theorem gl_conv_eq (R1 R2 B F M : SepProp) : (R1 ∗ R2 ∗ B) ∗ (F ∗ M) = (B ∗ F) ∗ ((R1 ∗ R2) ∗ M) := by ac_rfl

/-- **Beside `xcells`, what the chunks turn `M` into** (`gl_ms_loc`: copies' words named by the chunks). -/
theorem gl_xc_conv (nd : Nat) {x : GenA} {F M M' : SepProp}
    (h : (ROCells x.R ∗ ROCells32 x.R32) ∗ M ⊢ (ROCells x.R ∗ ROCells32 x.R32) ∗ M') :
    (genSig nd).xcells x ∗ (F ∗ M) ⊢ (genSig nd).xcells x ∗ (F ∗ M') := by
  show (ROCells x.R ∗ ROCells32 x.R32 ∗ x.b.cells) ∗ (F ∗ M) ⊢
    (ROCells x.R ∗ ROCells32 x.R32 ∗ x.b.cells) ∗ (F ∗ M')
  refine entails_trans (Entails.of_eq (gl_conv_eq _ _ _ _ _)) ?_
  refine entails_trans (sepConj_mono_right h) ?_
  exact Entails.of_eq (gl_conv_eq _ _ _ _ _).symm

/-! ### [57] `ib_classes_nfs` -/

/-- `ib_classes_nfs`' cells other than formerTys: the SHAPE, RD's `RD_NCLS` and `RD_MS`, the MS, the table. -/
def gl_nfsChunk (x : GenA) (hdr mw : List (BitVec 64)) (msA : BitVec 64) (msw : List (List (BitVec 64))) :
    SepProp :=
  G4T.ShapeRO x.pa hdr mw ∗ ((x.wR + 4#64) ↦₃₂ᵣ BitVec.ofNat 32 x.ms.length) ∗ ((x.wR + 24#64) ↦₆₄ᵣ msA) ∗
    G4.P3.msROw msA x.ms msw ∗ gl_tblW x.wT x.as x.tbl

/-- **`Lent ∗ X = sN.xcells`** at [57]. -/
theorem gl_nfs_cells_eq (x : GenA) (hdr mw : List (BitVec 64)) (msA f : BitVec 64)
    (msw : List (List (BitVec 64))) :
    G4.P3.ClassesNfs.cells (gl_nfsA x hdr mw msA f msw) = HsRO f (gl_fts x) ∗ gl_nfsChunk x hdr mw msA msw := by
  simp only [G4.P3.ClassesNfs.cells, gl_nfsA, gl_nfsChunk, gl_tblW]; ac_rfl

theorem gl_roPlain_tmajw (a : BitVec 64) (M : TargetMajor) (tm : List (BitVec 64)) : ROPlain (TmajROw a M tm) :=
  (ROPlain.pure _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
    ((gl_roPlain_hs _ _).sepConj ((gl_roPlain_hs _ _).sepConj ((gl_roPlain_cs _ _).sepConj (gl_roPlain_tbl _ _)))))

theorem gl_roPlain_msw : ∀ (a : BitVec 64) (ms : List TargetMajor) (msw : List (List (BitVec 64))),
    ROPlain (G4.P3.msROw a ms msw)
  | _, [], _ => by unfold G4.P3.msROw; exact ROPlain.emp
  | _, _ :: _, [] => by unfold G4.P3.msROw; exact ROPlain.pure _
  | a, M :: ms, tm :: msw => by
    unfold G4.P3.msROw; exact (gl_roPlain_tmajw a M tm).sepConj (gl_roPlain_msw _ ms msw)

theorem gl_roPlain_nfsChunk (x : GenA) (hdr mw : List (BitVec 64)) (msA : BitVec 64)
    (msw : List (List (BitVec 64))) : ROPlain (gl_nfsChunk x hdr mw msA msw) :=
  (gl_roPlain_shape _ _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
    ((gl_roPlain_msw _ _ _).sepConj (gl_roPlain_tblW _ _ _))))

/-- **`X ⊢ X ∗ X`** at [57]. -/
theorem gl_nfsChunk_dup (x : GenA) (hdr mw : List (BitVec 64)) (msA : BitVec 64) (msw : List (List (BitVec 64))) :
    gl_nfsChunk x hdr mw msA msw ⊢ gl_nfsChunk x hdr mw msA msw ∗ gl_nfsChunk x hdr mw msA msw :=
  Lend.dup (gl_roPlain_nfsChunk x hdr mw msA msw)

theorem gl_Cp_nfsChunk {x : GenA} {hdr mw rw : List (BitVec 64)} {msw : List (List (BitVec 64))}
    (hh : InRO x.R x.pa hdr)
    (hm : InRO x.R (shMembers hdr) mw) (hin : InRO x.R x.wR rw) (hl : rw.length = 4)
    (hc : (hi32 rw 0).toNat = x.ms.length) (hms : gl_GMsW x.R x.R32 x.b x.E (rw.getD 3 0#64) x.ms msw)
    (ht : GTbl x.R x.R32 x.wT x.as x.tbl) (hacc : ROAcc x.R) (hacc32 : ROAcc32 x.R32) :
    gl_Cp x.R x.R32 (gl_nfsChunk x hdr mw (rw.getD 3 0#64) msw) := by
  have h := gl_Cp_sep (gl_Cp_shape hh hm hacc) (gl_Cp_sep (gl_Cp_rd hin hl hc)
    (gl_Cp_sep (gl_Cp_msw (b := x.b) hacc hacc32 _ _ _ hms) (gl_Cp_tblW ht hacc hacc32)))
  rw [sepConj_assoc] at h
  exact h

theorem gl_InDom_nfsChunk {x : GenA} {hdr mw rw : List (BitVec 64)} (msw : List (List (BitVec 64)))
    (hh : InRO x.R x.pa hdr)
    (hm : InRO x.R (shMembers hdr) mw) (hin : InRO x.R x.wR rw) (hl : rw.length = 4)
    (hms : GMs x.R x.R32 x.b x.E (rw.getD 3 0#64) x.ms) (ht : GTbl x.R x.R32 x.wT x.as x.tbl) :
    gl_InDom x.R x.R32 (gl_nfsChunk x hdr mw (rw.getD 3 0#64) msw) := by
  have h := gl_InDom_sep (gl_InDom_shape hh hm) (gl_InDom_sep
    (gl_InDom_rd hin hl (BitVec.ofNat 32 x.ms.length) (rw.getD 3 0#64))
    (gl_InDom_sep (gl_InDom_msw (b := x.b) _ _ msw hms) (gl_InDom_tblW ht)))
  rw [sepConj_assoc] at h
  exact h

/-! ### [64] `ib_classes_ctors` -/

/-- `ib_classes_ctors`' cells other than formerTys and MS': RD's read facts, the SHAPE, the RD with its SLOT array,
the minor slots' payloads. -/
def gl_ccChunk (x : GenA) (hdr mw : List (BitVec 64)) (SA RC : BitVec 64) (Ps : List (BitVec 64)) : SepProp :=
  ⌜RdOK x.wR 16 ∧ RdOK SA (24 * x.rd.slots.length)⌝ ∗ G4T.ShapeRO x.pa hdr mw ∗
    G4T.MinorSlot.RdRO x.wR x.rd x.ms.length SA RC Ps ∗ G4T.ClassesCtors.minorPayloadsRO x.rd.slots Ps

/-- **`Lent ∗ X = sC.xcells`** at [64] (`Lent` = formerTys ∗ MS'). -/
theorem gl_cc_cells_eq (x : GenA) (hdr mw : List (BitVec 64)) (SA RC : BitVec 64) (Ps : List (BitVec 64))
    (f : BitVec 64) (v : List TargetMajor) (A : BitVec 64) :
    (gl_ccA x hdr mw SA RC Ps f v A).cells =
      (HsRO f (gl_fts x) ∗ G4T.msROc x.E A v) ∗ gl_ccChunk x hdr mw SA RC Ps := by
  simp only [G4T.ClassesCtors.Cc.cells, gl_ccA, gl_ccChunk]; ac_rfl

omit [XHost] in
theorem gl_roPlain_SlotCells (o : BitVec 64) (k m a b : BitVec 32) (P : BitVec 64) :
    ROPlain (G4T.MinorSlot.SlotCellsRO o k m a b P) := by
  unfold G4T.MinorSlot.SlotCellsRO
  exact (ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj
    ((ROPlain.pointsTo32RO _ _).sepConj (ROPlain.pointsTo64RO _ _))))

omit [XHost] in
theorem gl_roPlain_slotArr : ∀ (A : BitVec 64) (sls : List ClassSlot) (Ps : List (BitVec 64)),
    ROPlain (G4T.MinorSlot.slotArrRO A sls Ps)
  | _, [], _ => by unfold G4T.MinorSlot.slotArrRO; exact ROPlain.emp
  | _, _ :: _, [] => by unfold G4T.MinorSlot.slotArrRO; exact ROPlain.emp
  | A, sl :: sls, P :: Ps => by
    unfold G4T.MinorSlot.slotArrRO
    refine ROPlain.sepConj ?_ (gl_roPlain_slotArr _ sls Ps)
    cases sl <;> exact gl_roPlain_SlotCells _ _ _ _ _ _

omit [XHost] in
theorem gl_roPlain_rdRO (o : BitVec 64) (rd : ClassRead) (n : Nat) (SA RC : BitVec 64) (Ps : List (BitVec 64)) :
    ROPlain (G4T.MinorSlot.RdRO o rd n SA RC Ps) := by
  unfold G4T.MinorSlot.RdRO G4T.MinorSlot.RdCellsRO
  exact ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo32RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
    (ROPlain.pointsTo64RO _ _)))).sepConj (gl_roPlain_slotArr _ _ _)

theorem gl_roPlain_minor : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)),
    ROPlain (G4T.ClassesCtors.minorPayloadsRO sls Ps)
  | [], _ => by unfold G4T.ClassesCtors.minorPayloadsRO; exact ROPlain.emp
  | .motive _ :: _, [] => by unfold G4T.ClassesCtors.minorPayloadsRO; exact ROPlain.emp
  | .minor _ _ _ :: _, [] => by unfold G4T.ClassesCtors.minorPayloadsRO; exact ROPlain.emp
  | .motive _ :: sls, _ :: Ps => by unfold G4T.ClassesCtors.minorPayloadsRO; exact gl_roPlain_minor sls Ps
  | .minor _ _ ihs :: sls, P :: Ps => by
    unfold G4T.ClassesCtors.minorPayloadsRO
    exact ((ROPlain.pure _).sepConj (gl_roPlain_w32 _ _)).sepConj (gl_roPlain_minor sls Ps)

theorem gl_roPlain_ccChunk (x : GenA) (hdr mw : List (BitVec 64)) (SA RC : BitVec 64) (Ps : List (BitVec 64)) :
    ROPlain (gl_ccChunk x hdr mw SA RC Ps) :=
  (ROPlain.pure _).sepConj ((gl_roPlain_shape _ _ _).sepConj ((gl_roPlain_rdRO _ _ _ _ _ _).sepConj
    (gl_roPlain_minor _ _)))

omit [XHost] in
theorem gl_flat_len : ∀ ihs : List (Nat × Nat), (ihs.flatMap fun q => [q.1, q.2]).length = 2 * ihs.length
  | [] => rfl
  | q :: r => by rw [List.flatMap_cons, List.length_append, gl_flat_len r]; simp; omega

omit [XHost] in
theorem gl_ihWords_eq : ∀ ihs : List (Nat × Nat),
    G4T.MinorSlot.ihWords ihs = (ihs.flatMap fun q => [q.1, q.2]).map (BitVec.ofNat 32)
  | [] => rfl
  | (f, t) :: r => by
    simp only [G4T.MinorSlot.ihWords, List.flatMap_cons, List.map_append, gl_ihWords_eq r]; rfl

/-- A minor slot's payload (`GPayload`: the ih pairs as a u32 list) is its `IhCellsRO`. -/
theorem gl_hs_ih (P : BitVec 64) (ihs : List (Nat × Nat)) :
    HsRO P (ihs.flatMap fun q => [q.1, q.2]) ⊢ ⌜RdOK P (8 * ihs.length)⌝ ∗ G4T.MinorSlot.IhCellsRO P ihs := by
  unfold HsRO G4T.MinorSlot.IhCellsRO
  refine sepExists_elim fun vs => pure_elim fun ⟨hm, hr⟩ => ?_
  have hv : vs = G4T.MinorSlot.ihWords ihs := by
    rw [gl_ihWords_eq, ← hm, List.map_map]
    conv => lhs; rw [← List.map_id vs]
    congr 1; funext v; simp
  have hl : vs.length = 2 * ihs.length := by
    have := congrArg List.length hm
    rw [List.length_map] at this
    rw [this, gl_flat_len]
  subst hv
  refine pure_intro ?_
  rw [hl] at hr
  exact fun j hj => hr j (by omega)

theorem gl_Cp_minor {R : RO} {R32 : RO32} (hacc32 : ROAcc32 R32) : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)),
    (∀ j (hj : j < sls.length) (hj' : j < Ps.length), GPayload R32 sls[j] Ps[j]) →
    gl_Cp R R32 (G4T.ClassesCtors.minorPayloadsRO sls Ps)
  | [], _, _ => by unfold G4T.ClassesCtors.minorPayloadsRO; exact gl_Cp_emp R R32
  | .motive _ :: _, [], _ => by unfold G4T.ClassesCtors.minorPayloadsRO; exact gl_Cp_emp R R32
  | .minor _ _ _ :: _, [], _ => by unfold G4T.ClassesCtors.minorPayloadsRO; exact gl_Cp_emp R R32
  | .motive _ :: sls, _ :: Ps, h => by
    unfold G4T.ClassesCtors.minorPayloadsRO
    exact gl_Cp_minor hacc32 sls Ps fun j hj hj' => h (j + 1) (by simp; omega) (by simp; omega)
  | .minor c cn ihs :: sls, P :: Ps, h => by
    unfold G4T.ClassesCtors.minorPayloadsRO
    refine gl_Cp_sep ?_ (gl_Cp_minor hacc32 sls Ps fun j hj hj' => h (j + 1) (by simp; omega) (by simp; omega))
    have hp : U32In R32 P (ihs.flatMap fun q => [q.1, q.2]) := h 0 (by simp) (by simp)
    exact entails_trans (gl_Cp_hs (R := R) hp hacc32) (sepConj_mono_right (gl_hs_ih P ihs))

theorem gl_InDom_minor {R : RO} {R32 : RO32} : ∀ (sls : List ClassSlot) (Ps : List (BitVec 64)),
    (∀ j (hj : j < sls.length) (hj' : j < Ps.length), GPayload R32 sls[j] Ps[j]) →
    gl_InDom R R32 (G4T.ClassesCtors.minorPayloadsRO sls Ps)
  | [], _, _ => by unfold G4T.ClassesCtors.minorPayloadsRO; exact gl_InDom_emp R R32
  | .motive _ :: _, [], _ => by unfold G4T.ClassesCtors.minorPayloadsRO; exact gl_InDom_emp R R32
  | .minor _ _ _ :: _, [], _ => by unfold G4T.ClassesCtors.minorPayloadsRO; exact gl_InDom_emp R R32
  | .motive _ :: sls, _ :: Ps, h => by
    unfold G4T.ClassesCtors.minorPayloadsRO
    exact gl_InDom_minor sls Ps fun j hj hj' => h (j + 1) (by simp; omega) (by simp; omega)
  | .minor c cn ihs :: sls, P :: Ps, h => by
    unfold G4T.ClassesCtors.minorPayloadsRO
    refine gl_InDom_sep (gl_InDom_sep (gl_InDom_pure _ _ _) ?_)
      (gl_InDom_minor sls Ps fun j hj hj' => h (j + 1) (by simp; omega) (by simp; omega))
    have hp : U32In R32 P (ihs.flatMap fun q => [q.1, q.2]) := h 0 (by simp) (by simp)
    obtain ⟨w, hw, hmap⟩ := hp
    have hfl := gl_flat_len ihs
    have hlen : w.length = 2 * ihs.length := by
      have := congrArg List.length hmap
      rw [List.length_map, hfl] at this
      exact this
    have hil : (G4T.MinorSlot.ihWords ihs).length = 2 * ihs.length := by
      rw [gl_ihWords_eq, List.length_map, hfl]
    refine gl_InDom_words32 _ _ (gl_InRange_mono ?_ (gl_InRange_of_InRO32 hw))
    rw [hil, hlen]; exact Nat.le_refl _

omit [XHost] in
theorem gl_InDom_rdCells {R : RO} {R32 : RO32} {o : BitVec 64} {rw : List (BitVec 64)} (hin : InRO R o rw)
    (hl : rw.length = 4) (n c : Nat) (SA RC : BitVec 64) : gl_InDom R R32 (G4T.MinorSlot.RdCellsRO o n c SA RC) := by
  have hr := gl_InRange_of_InRO (R32 := R32) hin
  rw [hl] at hr
  unfold G4T.MinorSlot.RdCellsRO
  refine gl_InDom_sep (gl_InDom_ro32 (gl_InRange_mono (by omega) hr)) (gl_InDom_sep
    (gl_InDom_ro32 (gl_InRange_shift (d := 4) (gl_InRange_mono (by omega) hr))) (gl_InDom_sep
    (gl_InDom_ro64 (gl_InRange_shift (d := 8) (gl_InRange_mono (by omega) hr)))
    (gl_InDom_ro64 (gl_InRange_shift (d := 16) (gl_InRange_mono (by omega) hr)))))

/-- **`xcells` gives the RD with its SLOT array** (r_mc's equation `gl_xc_rdro`, `RD_MS` merged back). -/
theorem gl_xc_lend_rdro (nd : Nat) {x : GenA} {rw sw : List (BitVec 64)} (hin : InRO x.R x.wR rw)
    (hl : rw.length = 4) (hs : (lo32 rw 0).toNat = x.rd.slots.length) (hc : (hi32 rw 0).toNat = x.ms.length)
    (hsw : InRO x.R (rw.getD 1 0#64) sw) (hswl : sw.length = 3 * x.rd.slots.length)
    (hf : ∀ j (hj : j < x.rd.slots.length), lo32 sw (3 * j) = G4T.MinorSlot.slotKind x.rd.slots[j] ∧
      hi32 sw (3 * j) = G4T.MinorSlot.slotM x.rd.slots[j] ∧ lo32 sw (3 * j + 1) = G4T.MinorSlot.slotA x.rd.slots[j] ∧
      hi32 sw (3 * j + 1) = G4T.MinorSlot.slotB x.rd.slots[j]) :
    (genSig nd).xcells x ⊢ G4T.MinorSlot.RdRO x.wR x.rd x.ms.length (rw.getD 1 0#64) (rw.getD 2 0#64)
        (gl_Ps sw x.rd.slots.length) ∗ (genSig nd).xcells x := by
  have hr := gl_InRange_of_InRO (R32 := x.R32) hin
  rw [hl] at hr
  conv => lhs; rw [gl_xc_rdro nd hin hl hs hc hsw hswl hf]
  exact sepConj_mono_right (gl_xc_back nd
    (gl_InDom_ro64 (gl_InRange_shift (d := 24) (gl_InRange_mono (by omega) hr))))

omit [XHost] in
theorem gl_InDom_rdRO {x : GenA} {rw sw : List (BitVec 64)} (hin : InRO x.R x.wR rw)
    (hl : rw.length = 4) (hsw : InRO x.R (rw.getD 1 0#64) sw) (hswl : sw.length = 3 * x.rd.slots.length)
    (hf : ∀ j (hj : j < x.rd.slots.length), lo32 sw (3 * j) = G4T.MinorSlot.slotKind x.rd.slots[j] ∧
      hi32 sw (3 * j) = G4T.MinorSlot.slotM x.rd.slots[j] ∧ lo32 sw (3 * j + 1) = G4T.MinorSlot.slotA x.rd.slots[j] ∧
      hi32 sw (3 * j + 1) = G4T.MinorSlot.slotB x.rd.slots[j]) (n : Nat) :
    gl_InDom x.R x.R32
      (G4T.MinorSlot.RdRO x.wR x.rd n (rw.getD 1 0#64) (rw.getD 2 0#64) (gl_Ps sw x.rd.slots.length)) := by
  unfold G4T.MinorSlot.RdRO
  rw [← gl_slotArr x.rd.slots sw _ hswl hf]
  exact gl_InDom_sep (gl_InDom_rdCells hin hl _ _ _ _) (gl_InDom_words64 _ _ (gl_InRange_of_InRO hsw))

omit [XHost] in
theorem gl_Ps_get (sw : List (BitVec 64)) (n j : Nat) (h : j < (gl_Ps sw n).length) :
    (gl_Ps sw n)[j] = sw.getD (3 * j + 2) 0#64 := by
  simp [gl_Ps]

section Inst2

variable (T : TierI)

/-- **[57]: `sN.xcells` = formerTys' `HsRO` (lent) ∗ the chunk.** -/
theorem gl_W_nfs_cells (n : Nat) {a : IArgs T GA} (W : GlW T a) (f : BitVec 64) :
    (G4.P3.ClassesNfs.sig n).xcells (gl_xN W f) =
      HsRO f (a.a.p.formers.map (·.type)) ∗ gl_nfsChunk a.a.toGenA W.hdr W.mw a.a.msA W.msw :=
  gl_nfs_cells_eq _ _ _ _ _ _

/-- **[57]: `xcells` gives the chunk** (a copy; `xcells` stays whole). -/
theorem gl_W_nfs_lend (nd : Nat) (made : K → IArgs T GA → G T → SepProp) {a : IArgs T GA} (W : GlW T a)
    (hin : GenIn a.a.toGenA) (hacc : ROAcc a.a.R) (hacc32 : ROAcc32 a.a.R32) :
    (P0 T nd made).sig.xcells a.a ⊢
      gl_nfsChunk a.a.toGenA W.hdr W.mw a.a.msA W.msw ∗ (P0 T nd made).sig.xcells a.a := by
  rw [W.msA]
  exact gl_xc_lend (x := a.a.toGenA) nd
    (gl_Cp_nfsChunk W.shape.hdrIn W.shape.mwIn W.rdIn W.rdLen W.rdC W.mswF (gl_in_tbl hin) hacc hacc32)

/-- **After [57]: the chunk merges back into `xcells`.** -/
theorem gl_W_nfs_back (nd : Nat) (made : K → IArgs T GA → G T → SepProp) {a : IArgs T GA} (W : GlW T a)
    (hin : GenIn a.a.toGenA) :
    gl_nfsChunk a.a.toGenA W.hdr W.mw a.a.msA W.msw ∗ (P0 T nd made).sig.xcells a.a ⊢
      (P0 T nd made).sig.xcells a.a := by
  rw [W.msA]
  exact gl_xc_back (x := a.a.toGenA) nd
    (gl_InDom_nfsChunk W.msw W.shape.hdrIn W.shape.mwIn W.rdIn W.rdLen W.ms (gl_in_tbl hin))

/-- **[64]: `sC.xcells` = (formerTys' `HsRO` ∗ MS' `msROc a.a.E`) (lent) ∗ the chunk.** -/
theorem gl_W_cc_cells (n : Nat) {a : IArgs T GA} (W : GlW T a) (f : BitVec 64) (v : List TargetMajor)
    (A : BitVec 64) :
    (G4T.ClassesCtors.ccSig n).xcells (gl_xC W f v A) =
      (HsRO f (a.a.p.formers.map (·.type)) ∗ G4T.msROc a.a.E A v) ∗
        gl_ccChunk a.a.toGenA W.hdr W.mw (W.rw.getD 1 0#64) (W.rw.getD 2 0#64) (gl_Ps W.sw a.a.rd.slots.length) :=
  gl_cc_cells_eq _ _ _ _ _ _ _ _ _

theorem gl_W_pay {a : IArgs T GA} (W : GlW T a) : ∀ j (hj : j < a.a.rd.slots.length)
    (hj' : j < (gl_Ps W.sw a.a.rd.slots.length).length),
    GPayload a.a.R32 a.a.rd.slots[j] (gl_Ps W.sw a.a.rd.slots.length)[j] := by
  intro j hj hj'
  rw [gl_Ps_get]
  exact W.pay j hj

/-- **[64]: `xcells` gives the chunk.** -/
theorem gl_W_cc_lend (nd : Nat) (made : K → IArgs T GA → G T → SepProp) {a : IArgs T GA} (W : GlW T a)
    (hin : GenIn a.a.toGenA) (hacc : ROAcc a.a.R) (hacc32 : ROAcc32 a.a.R32) :
    (P0 T nd made).sig.xcells a.a ⊢
      gl_ccChunk a.a.toGenA W.hdr W.mw (W.rw.getD 1 0#64) (W.rw.getD 2 0#64) (gl_Ps W.sw a.a.rd.slots.length) ∗
        (P0 T nd made).sig.xcells a.a := by
  have h1 := gl_xc_lend (x := a.a.toGenA) nd (gl_Cp_shape W.shape.hdrIn W.shape.mwIn hacc)
  have h2 := gl_xc_lend_rdro (x := a.a.toGenA) nd W.rdIn W.rdLen W.rdS W.rdC W.swIn W.swLen W.swF
  have h3 := gl_xc_lend (x := a.a.toGenA) nd (gl_Cp_minor hacc32 _ _ (gl_W_pay T W))
  refine entails_trans h1 (entails_trans (sepConj_mono_right h2) (entails_trans
    (sepConj_mono_right (sepConj_mono_right h3)) ?_))
  unfold gl_ccChunk
  refine entails_trans (pure_intro (φ := RdOK a.a.wR 16 ∧ RdOK (W.rw.getD 1 0#64) (24 * a.a.rd.slots.length))
    ⟨fun j hj => gl_rd_rd hin hacc j (by omega), W.swRd⟩) ?_
  exact Entails.of_eq (by ac_rfl)

/-- **After [64]: the chunk merges back into `xcells`.** -/
theorem gl_W_cc_back (nd : Nat) (made : K → IArgs T GA → G T → SepProp) {a : IArgs T GA} (W : GlW T a) :
    gl_ccChunk a.a.toGenA W.hdr W.mw (W.rw.getD 1 0#64) (W.rw.getD 2 0#64) (gl_Ps W.sw a.a.rd.slots.length) ∗
        (P0 T nd made).sig.xcells a.a ⊢ (P0 T nd made).sig.xcells a.a :=
  gl_xc_back (x := a.a.toGenA) nd (gl_InDom_sep (gl_InDom_pure _ _ _) (gl_InDom_sep
    (gl_InDom_shape W.shape.hdrIn W.shape.mwIn) (gl_InDom_sep (gl_InDom_rdRO W.rdIn W.rdLen W.swIn W.swLen W.swF _)
      (gl_InDom_minor _ _ (gl_W_pay T W)))))

end Inst2

end ConLecheX86.F2.Prove.F11.Dgen
