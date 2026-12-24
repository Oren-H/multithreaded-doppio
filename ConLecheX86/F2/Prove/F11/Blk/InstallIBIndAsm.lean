import ConLecheX86.F2.Prove.F11.Blk.InstallIBModel
import ConLecheX86.F2.Prove.F11.Blk.InstallIBMeas
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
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
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F11.Blk.InstallIBEntry
import ConLecheX86.F2.Prove.F11.Blk.IndAsmPieces
import ConLecheX86.F2.Compose.Bridge.DropVars
import ConLecheX86.F2.Prove.F11.Blk.BandHmemC
import ConLecheX86.F2.Prove.F11.Blk.InstallIBBumpCaps

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove.F11.Blk.IIns
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Blk ConLecheX86.Prove.F11.Blk.IIns

open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Blk

/-! ## List surgery: one descriptor of the DL words replaced -/

private def dlSet (dws : List (BitVec 64)) (i : Nat) (dw : List (BitVec 64)) : List (BitVec 64) :=
  dws.take (1 + 8 * i) ++ dw ++ dws.drop (9 + 8 * i)

/-! ## Word lists in memory -/

/-- An address and two offsets. -/
private theorem ofs_add (o : BitVec 64) (c d : Nat) :
    o + BitVec.ofNat 64 c + BitVec.ofNat 64 d = o + BitVec.ofNat 64 (c + d) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  lia

/-- **The word after descriptor `i`**: the band leaves the tail of the DL at `dl + (8 + 64 i) + 64`, one
descriptor past the one it wrote, while `indAfterMem` spells the same address `dl + (72 + 64 i)`. Both are the
same bytes; only the offset arithmetic differs, and it is a `Nat` sum inside `BitVec.ofNat`, which neither
address normaliser folds. -/
private theorem dl_tail_addr (d : BitVec 64) (i : Nat) :
    d + BitVec.ofNat 64 (8 + 64 * i) + 64#64 = d + BitVec.ofNat 64 (72 + 64 * i) := by
  rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ofs_add,
    show 8 + 64 * i + 64 = 72 + 64 * i from by lia]

/-- The cells of an append are the two runs. -/
private theorem words64_app (a : BitVec 64) : ∀ (xs ys : List (BitVec 64)),
    (a ↦₆₄* (xs ++ ys)) = (a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys)
  | [], _ => by
    simp only [List.nil_append, pointsToWords64_nil, emp_sepConj, List.length_nil, Nat.mul_zero]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  | x :: xs, ys => by
    rw [List.cons_append, pointsToWords64_cons, pointsToWords64_cons,
      words64_app (a + 8#64) xs ys, sepConj_assoc]
    have e : a + 8#64 + BitVec.ofNat 64 (8 * xs.length)
        = a + BitVec.ofNat 64 (8 * (x :: xs).length) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofs_add,
        show 8 + 8 * xs.length = 8 * (x :: xs).length from by simp only [List.length_cons]; lia]
    rw [e]

/-! ## The region -/

private theorem sat_sepExists {α : Type} {P : α → SepProp} {m : DataMem} (x : α)
    (h : (P x).Satisfies m) : (SepProp.sepExists P).Satisfies m :=
  SepProp.Satisfies.mono (SepProp.sepExists_intro x) h

private theorem wpS_sepExists [XHost] {α : Type} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P : α → SepProp}
    (h : ∀ x, wpS p Q E s (P x).Satisfies) : wpS p Q E s (∃∗ x, P x).Satisfies :=
  fun m ⟨hh, ⟨x, hx⟩, hk⟩ => h x m ⟨hh, hx, hk⟩

/-- A copy of a record of the chunks is one with the chunks. -/
private theorem ro_eq {R : RO} {b : BitVec 64} {rec : List (BitVec 64)} (h : InRO R b rec) :
    (ROCells R ∗ (b ↦₆₄ᵣ* rec)) = ROCells R :=
  SepProp.ext (funext fun hh => propext ⟨fun x => ro_give h hh x, fun x => ro_take h hh x⟩)

private theorem roAcc_mem [XHost] {R : RO} {c : BitVec 64 × List (BitVec 64)} (hR : ROAcc R) (hc : c ∈ R) :
    RdOK c.1 (8 * c.2.length) := by
  induction R with
  | nil => cases hc
  | cons c' R ih =>
    simp only [ROAcc] at hR
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hR.1
    · exact ih hR.2 hc

private theorem roAcc_rd [XHost] {R : RO} {b : BitVec 64} {rec : List (BitVec 64)} (hR : ROAcc R)
    (h : InRO R b rec) : RdOK b (8 * rec.length) := by
  obtain ⟨c, hc, o, rfl, hl, -⟩ := h
  exact (roAcc_mem hR hc).sub (8 * o) (8 * rec.length) (by lia)

/-- The return slot split off the top of the stack grant. -/
private theorem split8 [XHost] {lo r : BitVec 64} (h : lo.toNat + 8 ≤ r.toNat) :
    memRegion lo (r.toNat - lo.toNat)
      = memRegion (r - 8#64) 8 ∗ memRegion lo ((r - 8#64).toNat - lo.toNat) := by
  have hr := r.isLt
  have e8 : (r - 8#64).toNat = r.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [e8]
  exact memRegion_split_below (n := 8) h

private theorem region40 [XHost] (a : BitVec 64) :
    memRegion a 40 = memRegion a 8 ∗ (memRegion (a + 8#64) 8 ∗ (memRegion (a + 16#64) 8 ∗
      (memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8))) := by
  have s1 := memRegion_split a 8 32 (by lia)
  have s2 := memRegion_split (a + 8#64) 8 24 (by lia)
  have s3 := memRegion_split (a + 16#64) 8 16 (by lia)
  have s4 := memRegion_split (a + 24#64) 8 8 (by lia)
  have a1 : a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a3 : a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  simp only [Nat.reduceAdd] at s1 s2 s3 s4
  rw [a1] at s2; rw [a2] at s3; rw [a3] at s4
  rw [s1, s2, s3, s4]

/-- A pure fact inside a callee's records, the fourth factor. -/
private theorem sat_pure_in4 {φ : Prop} {A B C D E' G F : SepProp} {m : DataMem}
    (hm : m ⊨ A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E')) ∗ G ∗ F) : φ ∧ m ⊨ A ∗ B ∗ C ∗ (D ∗ E') ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_pure_left_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C,
    sepConj_pure_left_comm B, sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

/-- The same, in front of a `wpS`. -/
private theorem wpS_pure_in4 [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B C D E' G F : SepProp}
    (h : φ → wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ C ∗ (D ∗ E') ∗ G ∗ F))) :
    wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ C ∗ (D ∗ (⌜φ⌝ ∗ E')) ∗ G ∗ F)) :=
  fun m hm => let ⟨hφ, hm'⟩ := sat_pure_in4 hm; h hφ m hm'

/-- The forty bytes at `a + 24` as five words at the folded offsets `a + 24 … a + 56`, the form the
descriptor cells carry (the cancellation matches addresses syntactically). -/
private theorem region40_at [XHost] (a : BitVec 64) :
    memRegion (a + 24#64) 40 = memRegion (a + 24#64) 8 ∗ (memRegion (a + 32#64) 8 ∗
      (memRegion (a + 40#64) 8 ∗ (memRegion (a + 48#64) 8 ∗ memRegion (a + 56#64) 8))) := by
  rw [region40 (a + 24#64), show a + 24#64 + 8#64 = a + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 24#64 + 16#64 = a + 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 24#64 + 24#64 = a + 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 24#64 + 32#64 = a + 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- The five words the caps callee hands back at `D + 24` (`capsOut`), as five cells at the folded
offsets `D + 24 … D + 56`. The block stores the projection table into the one at `D + 48`
(`movq %rcx,48(%r12)`), and the store rule matches the address syntactically. -/
private theorem words5_at [XHost] (a v0 v1 v2 v3 v4 : BitVec 64) :
    ((a + 24#64) ↦₆₄* [v0, v1, v2, v3, v4]) =
      ((a + 24#64) ↦₆₄ v0 ∗ ((a + 32#64) ↦₆₄ v1 ∗ ((a + 40#64) ↦₆₄ v2 ∗
        ((a + 48#64) ↦₆₄ v3 ∗ ((a + 56#64) ↦₆₄ v4 ∗ emp))))) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil,
    show a + 24#64 + 8#64 = a + 32#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 32#64 + 8#64 = a + 40#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 40#64 + 8#64 = a + 48#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show a + 48#64 + 8#64 = a + 56#64 from by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]

/-- One part next to `anyHeap` is absorbed into it. -/
private theorem any_frame' [XHost] {A R : SepProp} {m : DataMem} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

private theorem any_absorb' [XHost] {A R : SepProp} {m : DataMem} (hm : m ⊨ anyHeap ∗ (A ∗ R)) :
    m ⊨ anyHeap ∗ R := by
  rw [← SepProp.sepConj_assoc] at hm; exact any_frame' hm

/-- The handles of a constant's common data stay live at a later store. -/
private theorem cvLiveN_ext {st st' : Store} {cv : CValH} (h : CVLiveN st cv) (hx : st.Ext st') :
    CVLiveN st' cv :=
  ⟨h.1.ext hx, h.2.1.ext hx, fun n hn => (h.2.2 n hn).ext hx⟩

/-- The block's handles stay live at a later store. -/
private theorem shapeLive_ext {st st' : Store} {p : BlockShape} (h : ShapeLive st p) (hx : st.Ext st') :
    ShapeLive st' p :=
  ⟨fun ms hms => ⟨cvLiveN_ext (h.1 ms hms).1 hx, (h.1 ms hms).2.1.ext hx,
      fun c hc => cvLiveN_ext ((h.1 ms hms).2.2 c hc) hx⟩,
    h.2.1.ext hx, fun n hn => (h.2.2 n hn).ext hx⟩

private theorem iAt_unfold (T : TierI) {β : Type} (y : IArgs T β) (x : KImg T.V) (φ : Nat)
    (rt : BitVec 64) (xc : SepProp) (r : BitVec 64) (F : SepProp) :
    IAt T y x φ rt xc r F
      = (KCells T.V y.S y.B x ∗ KnotWords y.S y.lim φ false ∗ IbRoom y.S y.rb rt y.rl ∗ xc ∗
          memRegion y.lo (r.toNat - y.lo.toNat) ∗ F) := rfl

private theorem store_fld_lo32 (ws : List (BitVec 64)) (j : Nat) :
    ConLecheX86.Prove.Store.fld (ws.getD j 0#64) 0 32 = (lo32 ws j).toNat := by
  show (ws.getD j 0#64).toNat / 2 ^ 0 % 2 ^ 32 = _
  simp [lo32, BitVec.toNat_setWidth]

/-- and `Store.fld _ 32 32` is its `hi32`. -/
private theorem store_fld_hi32 (ws : List (BitVec 64)) (j : Nat) :
    ConLecheX86.Prove.Store.fld (ws.getD j 0#64) 32 32 = (hi32 ws j).toNat := by
  show (ws.getD j 0#64).toNat / 2 ^ 32 % 2 ^ 32 = _
  simp [hi32, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The word count of a table, as an EQUATION. `Tbl.tabWords` is a def of a `Nat`, so to `omega` it is an opaque atom: `omega` is linear in
atoms and never unfolds a definition. Handed this, the length goals of the table's words become arithmetic it
can do. -/
private theorem tabWords_eq (nF : Nat) : Tbl.tabWords nF = 2 + (nF + 1) / 2 := rfl

/-- **CG's ghost constant is member `i`'s DECLARED former.** The cut's next ghost names it through
`fmList p = (p.members.map (·.declared)).zipIdx`, the `ovl_push` call through
`ms.declared`; this is the one equation between the two, and the stitch needs it at the back edge. -/
private theorem fm_declared {p : BlockShape} {i : Nat} (h : i < p.members.length) :
    ((ConLecheX86.Prove.F11.Blk.IIns.fmList p).getD i default).1 = p.members[i].declared := by
  have hl : i < (ConLecheX86.Prove.F11.Blk.IIns.fmList p).length := by rw [ConLecheX86.Prove.F11.Blk.IIns.fmList_length]; exact h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  first
    | simp [ConLecheX86.Prove.F11.Blk.IIns.fmList]
    | simp [ConLecheX86.Prove.F11.Blk.IIns.fmList, List.getElem_zipIdx, List.getElem_map]
    | (dsimp only [Option.getD]; simp [ConLecheX86.Prove.F11.Blk.IIns.fmList])

private theorem len8_cases (l : List (BitVec 64)) (h : l.length = 8) :
    ∃ w0 w1 w2 w3 w4 w5 w6 w7, l = [w0, w1, w2, w3, w4, w5, w6, w7] := by
  match l, h with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _ => exact ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩

/-- Writing descriptor `i` back as it was. -/
private theorem dlSet_self {dws : List (BitVec 64)} {i : Nat} : dlSet dws i (dlDesc dws i) = dws := by
  unfold dlSet dlDesc
  rw [show dws.drop (9 + 8 * i) = (dws.drop (1 + 8 * i)).drop 8 by
      rw [List.drop_drop]; congr 1; lia,
    List.append_assoc, List.take_append_drop, List.take_append_drop]

variable [XHost] {W : ConLecheX86.F2.Prove.F7.KView} {K : EnvV → Nat → Bool → KnotH} {I : IndCtx RState}
  {hI : I = indCtxK K I.checkConstantVal false}
  {hN : ∀ S B x, SepProp.NoRO (KCells (ConLecheX86.F2.Prove.F7.KView.withEnv W) S B x)}

/-- The low half of a word after `movl u, 0(..)`, `movl v, 4(..)`. -/
private theorem putW2_lo (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v)).toNat = u.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 Width.W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt
  have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, h2]
  lia

/-- The high half of that word. -/
private theorem putW2_hi (w : BitVec 64) (u v : BitVec 32) :
    (BitVec.setWidth 32 (putW (putW w 0 .W32 u) 4 .W32 v >>> 32)).toNat = v.toNat := by
  have h1 := toNat_putW w 0 .W32 u (by decide)
  have h2 := toNat_putW (putW w 0 Width.W32 u) 4 .W32 v (by decide)
  have hu := u.isLt
  have hv := v.isLt
  have hy := (putW w 0 Width.W32 u).isLt
  have hw := w.isLt
  simp only [Width.bytes, Nat.reduceMul, Nat.reducePow, Nat.reduceAdd, Nat.mul_zero, Nat.pow_zero,
    Nat.mod_one, Nat.zero_add, Nat.mul_one] at h1 h2
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, h2, Nat.shiftRight_eq_div_pow]
  lia

/-- **The two `u32At`s are the same u32.** `TableIn` names a table's field bodies
through `ConLecheX86.Prove.Env.u32At tw 2 j` (a `Nat`, a word offset and an index) and `Tbl.TabAt` through `u32At tw (4 + j)` (a `BitVec 32`, a half-word index); `(4 + j) / 2` is
`2 + j / 2` and `(4 + j) % 2` is `j % 2`, so they read the same half of the same word. -/
private theorem u32At_half (ws : List (BitVec 64)) (j : Nat) :
    ConLecheX86.Prove.Env.u32At ws 2 j = (u32At ws (4 + j)).toNat := by
  have hd : (4 + j) / 2 = 2 + j / 2 := by lia
  have hm : (4 + j) % 2 = j % 2 := by lia
  unfold ConLecheX86.Prove.Env.u32At u32At
  rw [hd, hm]
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by lia) with h | h <;> rw [h]
  · simp [lo32, Store.fld, BitVec.toNat_setWidth]
  · simp [hi32, Store.fld, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]

private theorem callEntry_rsi (s : MachineData) (ra : Int64) :
    (callEntry s ra).noMem.regs.rsi = s.regs.rsi := by
  simp [callEntry, Reg64s.get64, Reg64s.set64]

/-- A pure fact at the end of a callee's records (`A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F`, the call rule's `IAt`). -/
private theorem sat_pure_r4 {φ : Prop} {A B C D G F : SepProp} {mm : Mem 64}
    (hm : mm ⊨ A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F) : φ ∧ mm ⊨ A ∗ B ∗ C ∗ D ∗ G ∗ F := by
  obtain ⟨h, hh, hk⟩ := hm
  rw [sepConj_comm D, sepConj_assoc (⌜φ⌝), sepConj_pure_left_comm C, sepConj_pure_left_comm B,
    sepConj_pure_left_comm A, pure_sepConj] at hh
  exact ⟨hh.1, h, hh.2, hk⟩

private theorem wpS_pure_r4 [XHost] {φ : Prop} {p : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {A B C D G F : SepProp}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ D ∗ G ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (D ∗ ⌜φ⌝) ∗ G ∗ F)) :=
  fun mm hmm => let ⟨hφ, hm'⟩ := sat_pure_r4 hmm; h hφ mm hm'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem r_ind_asm {k : Nat} (hk : XInfixAt code k)
    (FA : RO → BitVec 64 → BlockShape → Prop) (nd nc : Nat) (hnc : 160 + nc ≤ nd)
    (hCA : (capsC (envTier W K I hI hN) FA nc).Meets 0 (Kraken.Labels.label! "ib_caps_at"))
    (hCM : (crecMakeGIC W K I hI hN nc).Meets 0 (Kraken.Labels.label! "ib_crec_make"))
    (hOP : (ovlPushICN (envTier W K I hI hN) CR0 nc).Meets 0 (Kraken.Labels.label! "ovl_push"))
    (a : IArgs (envTier W K I hI hN) InA) (F : SepProp) (ra : Int64) (t : MachineData)
    (dl : BitVec 64) (isRec : Bool) (i : Nat) (g : Mid (envTier W K I hI hN)) :
    (cuts2 (envTier W K I hI hN) CR0 FA nd a F ra t).Region
      ((installIC (envTier W K I hI hN) CR0 FA nd).Outcome 0 a F ra t) (.ind dl isRec i g) := by
  xenter hk
  obtain ⟨hregs, hok, hbnd, hrbp, hr13, hr12, hik, hcsl, σ0, σf, hIR, hFT, hσf⟩ := hpre
  obtain ⟨htsp, hrbx, h14, h15, hS, hB, hdf, hkept, ⟨s0, hs0, hargs, hacc⟩, halg⟩ := id hregs
  obtain ⟨-, -, ⟨⟨hdi, hshin, hlive⟩, hqq, hTQ, hFA, hRsF, hrclive, hdecl, hbtop, hrulN, hlpsA⟩, -, hφt, hlim,
      hneed, -⟩ :=
    id hargs
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  obtain ⟨hdr, hinS, hshdr, hShNC, hShNR, hRsFj⟩ := hRsF
  obtain ⟨hhl, hK, hNP, hRS, hLG, hLps, hMs⟩ := id hshdr
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + nd ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by
    rw [htsp]; exact BitVec.add_sub_cancel _ _
  have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
    have := harea.below (n := 80) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 80 = s.regs.rsp.toBitVec - 8#64 by
      rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hrdS : RdOK a.a.pa (8 * hdr.length) := roAcc_rd hxa.1 hinS
  have hrdQ : RdOK a.a.q (8 * a.a.qws.length) := hxa.2.2
  have hrdStk : RdOK a.lo (t.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat) :=
    RdOK.of_wr harea.2.2
  have hwrStk : WrOK a.lo (t.regs.rsp.toBitVec.toNat + 8 - a.lo.toNat) := harea.2.2
  have hrbxN : s.regs.rbx.toBitVec.toNat = a.a.pa.toNat := by rw [hrbx]
  have hrbpN : s.regs.rbp.toBitVec.toNat = a.a.q.toNat := by rw [hrbp]
  have hloS : a.lo.toNat + 56 ≤ s.regs.rsp.toBitVec.toNat := by lia
  have hhl9 : hdr.length = 9 := hhl
  have hshK : (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat = a.a.p.k := by
    rw [show (hdr.getD 0 0#64) >>> 0 = hdr.getD 0 0#64 by simp, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]
    exact hK
  refine wpS_sepExists (fun c0 => wpS_sepExists (fun c1 => wpS_sepExists (fun c2 => ?_)))
  delta MidMem ConLecheX86.Prove.F11.Blk.IIns.Saved
  dsimp only [ConLecheX86.Prove.F11.Blk.IIns.slotsInd]
  rw [← ro_eq hinS, ← hrbx]
  xrunH hk
  case ht.h.h =>
    rename_i hz
    have hik' : i = a.a.p.k := by rw [← hr13, hz, hshK]
    subst hik'
    xcut (.mem dl isRec 0 g)
    case pre =>
      refine ⟨⟨htsp, hrbx, h14, h15, hS, hB, hdf, hkept, ⟨s0, hs0, hargs, hacc⟩, halg⟩, hok, hbnd,
        ?_, Nat.zero_le _, ?_, ⟨hdr, ⟨hdr, hinS, hshdr, rfl⟩, ?_, hShNC, hShNR⟩,
        ⟨g.cs, σ0, σf, hIR, ?_, ?_, ?_⟩⟩
      · show (BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))).toNat = _
        rw [hshK, Nat.sub_zero]
      · rw [hr12, hcsl]
      · simp [MsAddr]
      · exact hFT
      · simp [ConLecheX86.Prove.F11.Blk.IIns.ctorsTake]
      · exact hσf
    case mem =>
      refine sat_sepExists c0 (sat_sepExists c1 (sat_sepExists c2 ?_))
      delta MidMem ConLecheX86.Prove.F11.Blk.IIns.Saved
      dsimp only [ConLecheX86.Prove.F11.Blk.IIns.slotsInd]
      rw [← ro_eq hinS, ← hrbx]
      exact hm
    case meas => exact meas_ind_mem (envTier W K I hI hN) hbnd
  case h.h.hf.h.h =>
    have hne : (s.regs.r13.toBitVec ==
        BitVec.setWidth 64 (BitVec.setWidth 32 (hdr.getD 0 0#64 >>> 0))) = false := by assumption
    have hik2 : i < a.a.p.k := by
      rcases Nat.lt_or_ge i a.a.p.k with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [hshK]; lia)) (beq_eq_false_iff_ne.1 hne)
    obtain ⟨hdwl, hdw0, htbl, hts', htqe, hcsle, hrep', hgeo, hka', hext, hφ, hext_pk, hdlrt, hmrt, hrtle,
      hroom', hrecs, hwrl, hdesc⟩ := id hok
    have hA0 : Area0Facts g.x.env a.a.b := by
      refine ⟨?_, hbtop⟩
      first
        | exact (And.left hrep'.2.2.1).rws_len
        | exact hrep'.2.2.1.rws_len
        | exact hrep'.2.2.1.1.rws_len
    have hdwl8 : 9 + 8 * i ≤ g.dws.length := by rw [hdwl]; lia
    obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hdw⟩ :=
      len8_cases (dlDesc g.dws i)
        (by unfold dlDesc; rw [List.length_take, List.length_drop]; lia)
    have htkl : (g.dws.take (1 + 8 * i)).length = 1 + 8 * i := by
      rw [List.length_take]; lia
    have hD : dl + BitVec.ofNat 64 (8 * (g.dws.take (1 + 8 * i)).length) = s.regs.r12.toBitVec := by
      rw [htkl, hr12, show 8 * (1 + 8 * i) = 8 + 64 * i from by lia]
    have hlen8 : ([w0, w1, w2, w3, w4, w5, w6, w7] : List (BitVec 64)).length = 8 := rfl
    have hA2 : dl + BitVec.ofNat 64
        (8 * (g.dws.take (1 + 8 * i) ++ [w0, w1, w2, w3, w4, w5, w6, w7]).length)
        = s.regs.r12.toBitVec + BitVec.ofNat 64 64 := by
      rw [List.length_append, htkl, hlen8,
        show 8 * (1 + 8 * i + 8) = 8 + 64 * i + 64 from by lia, ← ofs_add, hr12]
    have hsplit : (dl ↦₆₄* dlSet g.dws i (dlDesc g.dws i)) =
        ((dl ↦₆₄* g.dws.take (1 + 8 * i)) ∗
          ((s.regs.r12.toBitVec ↦₆₄* [w0, w1, w2, w3, w4, w5, w6, w7]) ∗
            ((s.regs.r12.toBitVec + BitVec.ofNat 64 64) ↦₆₄* g.dws.drop (9 + 8 * i)))) := by
      unfold dlSet
      rw [words64_app, words64_app, hdw, hD, hA2, sepConj_assoc]
    rw [dlSet_self] at hsplit
    rw [hsplit]
    simp only [pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp]
    xnormt
    have hb : ConLecheX86.Prove.F11.Blk.IIns.remSteps a.a.p.members + a.a.p.recs.length < 2 ^ 40 := hbnd
    have hkb : a.a.p.k ≤ ConLecheX86.Prove.F11.Blk.IIns.remSteps a.a.p.members := by
      simpa [BlockShape.k] using ConLecheX86.Prove.F11.Blk.IIns.length_le_remSteps a.a.p.members
    have hdlrtN : dl.toNat = a.rt.toNat := by rw [hdlrt]
    have hrlb : dl.toNat + 8 * g.dws.length ≤ a.rl.toNat := by
      have h2 := hroom'.le2
      lia
    have hdwN : 8 * g.dws.length = 8 + 64 * (a.a.p.k + a.a.p.numCtors + a.a.p.recs.length) := by
      rw [hdwl]; lia
    have hroomW : WrOK a.rt (a.rl.toNat - a.rt.toNat) := hra.2.2.2
    have hDoff : (s.regs.r12.toBitVec - a.rt).toNat = 8 + 64 * i := by
      rw [hr12, ← hdlrt, bv_add_sub_cancel_left, BitVec.toNat_ofNat]
      have := a.rl.isLt
      lia
    have hD24e : s.regs.r12.toBitVec + 24#64 = dl + BitVec.ofNat 64 (32 + 64 * i) := by
      rw [hr12, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ofs_add]
      congr 2
      lia
    have hD24 : (s.regs.r12.toBitVec + 24#64 - a.rt).toNat = 32 + 64 * i := by
      rw [hD24e, ← hdlrt, bv_add_sub_cancel_left, BitVec.toNat_ofNat]
      have := a.rl.isLt
      lia
    have hWD : WrOK s.regs.r12.toBitVec 8 := hroomW.within (by rw [hDoff]; lia)
    have hWD24 : WrOK (s.regs.r12.toBitVec + 24#64) 40 := hroomW.within (by rw [hD24]; lia)
    xrunH hk
    refine wpS_callIW (envTier W K I hI hN) (F := ?F1) ?htgt hCA
      (⟨a.S, a.B, EnvV.pushAll g.cs a.fe, g.x, g.σ, g.φ, a.lo, a.lim, a.rb,
        midRt (envTier W K I hI hN) dl g, a.rl,
        ⟨a.a.toShA, i, isRec, s.regs.r12.toBitVec⟩⟩ : IArgs (envTier W K I hI hN) G2.CapsA)
      ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf
      ?hret ?hend
    case htgt => xtgt
    case hmem =>
      delta IAt G2.capsSig
      dsimp only
      rw [split8 (lo := a.lo) (r := s.regs.rsp.toBitVec) (by lia), region40_at]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨⟨hrbx, ⟨hdr, hinS, hshdr⟩, shapeLive_ext hlive hext⟩, hr13, ?_, rfl, hFA⟩
      cases isRec <;> rfl
    case hrep => exact hrep'
    case htop => exact Nat.le_trans hφ hφt
    case hlo => exact hlim
    case hneed => show a.lo.toNat + (48 + nc) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
    case hroom => exact hroom'
    case hw => trivial
    case hacc => exact hka'
    case hracc => exact hra.mono hrtle hroom'.le2
    case hxacc => exact ⟨hxa.1, hWD, hWD24⟩
    case harea => exact harea'
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (installIC.out_end_of (envTier W K I hI hN) hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · first
        | (simp only [← SepProp.sepConj_assoc] at hm'; exact any_frame' hm')
        | exact any_frame' hm'
    case hret =>
      intro s1 v σ1 x1 φ1 rt1 hM1 _ hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
      have hmi : i < a.a.p.members.length := hik2
      obtain ⟨en, hinE, hlE, hEnm, hEty, hEdty, hEidx, hEnc, hElps, hEcs⟩ := hMs i hmi
      have hilt : i < 2 ^ 40 := by lia
      have h40 : s.regs.r13.toBitVec * 40#64 = BitVec.ofNat 64 (40 * i) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul, hr13]
        simp only [BitVec.toNat_ofNat]
        lia
      have hMsA : G2.shMembers hdr + BitVec.ofNat 64 (40 * i)
          = hdr.getD 6 0#64 + s.regs.r13.toBitVec * 40#64 := by
        show hdr.getD 6 0#64 + BitVec.ofNat 64 (40 * i)
          = hdr.getD 6 0#64 + s.regs.r13.toBitVec * 40#64
        rw [h40]
      rw [hMsA] at hinE
      have hrdE : RdOK (hdr.getD 6 0#64 + s.regs.r13.toBitVec * 40#64) 40 := by
        have := roAcc_rd hxa.1 hinE
        rwa [hlE] at this
      obtain ⟨esQ, hesQl, -, hQl, hQ64, -, -⟩ := hTQ
      have hqlen : 1 + i < a.a.qws.length := by lia
      have hqlen' : i + 1 < a.a.qws.length := by lia
      have hD8e : s.regs.r12.toBitVec + 8#64 = dl + BitVec.ofNat 64 (16 + 64 * i) := by
        rw [hr12, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofs_add]
        congr 2
        lia
      have hD16e : s.regs.r12.toBitVec + 16#64 = dl + BitVec.ofNat 64 (24 + 64 * i) := by
        rw [hr12, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofs_add]
        congr 2
        lia
      have hD48e : s.regs.r12.toBitVec + 48#64 = dl + BitVec.ofNat 64 (56 + 64 * i) := by
        rw [hr12, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ofs_add]
        congr 2
        lia
      have hW8 : WrOK (s.regs.r12.toBitVec + 8#64) 8 := hroomW.within (by
        rw [hD8e, ← hdlrt, bv_add_sub_cancel_left, BitVec.toNat_ofNat]
        have := a.rl.isLt
        lia)
      have hW16 : WrOK (s.regs.r12.toBitVec + 16#64) 8 := hroomW.within (by
        rw [hD16e, ← hdlrt, bv_add_sub_cancel_left, BitVec.toNat_ofNat]
        have := a.rl.isLt
        lia)
      have h48x : WrOK (s.regs.r12.toBitVec + 48#64) 8 := hroomW.within (by
        rw [hD48e, ← hdlrt, bv_add_sub_cancel_left, BitVec.toNat_ofNat]
        have := a.rl.isLt
        lia)
      delta IAt G2.capsSig
      dsimp only
      delta G2.capsOut
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine wpS_sepExists (fun aw => wpS_sepExists (fun cw => ?_))
      refine wpS_pure_in4 (fun ⟨hLaw, hLcw, hrt1e⟩ => ?_)
      have hEa : IndBand.entA hdr i = hdr.getD 6 0#64 + s.regs.r13.toBitVec * 40#64 := hMsA
      rw [← ro_eq hinE, ← hEa]
      letI : @ConLecheX86.Link.Ind.IndLaw RState (envTier W K I hI hN).I :=
        ConLecheX86.F2.Compose.Bridge.dvLaw (envTier W K I hI hN)
      have hCA0 := hM1
      rw [ConLecheX86.Link.Ind.blockCapsAt_split] at hM1
      obtain ⟨nz, σnz, hnzrun, hpure⟩ := ConLecheX86.Link.Ind.AM.bind_ok hM1
      obtain ⟨rfl, rfl⟩ := ConLecheX86.Link.Ind.AM.pure_ok hpure
      have hmsi : a.a.p.members[i]? = some a.a.p.members[i] := List.getElem?_eq_getElem hmi
      have hfmd : ((ConLecheX86.Prove.F11.Blk.IIns.fmList a.a.p).getD i default).1 = a.a.p.members[i].declared := fm_declared hmi
      rw [words5_at]
      have hrdS9 := hrdS
      rw [hhl9] at hrdS9
      have hrdS72 : RdOK s.regs.rbx.toBitVec 72 := by rw [hrbx]; exact hrdS9
      have hrdQ' : RdOK s.regs.rbp.toBitVec (8 * a.a.qws.length) := by rw [hrbp]; exact hrdQ
      have hrdE' : RdOK (IndBand.entA hdr i) 40 := by rw [hEa]; exact hrdE
      have hr13B : s.regs.r13.toBitVec = BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [hr13, BitVec.toNat_ofNat]
        lia
      refine wpS_conseq (fun m hm => ?_)
        (IndBand.band_meets _ ?_ hdr en a.a.qws i w1 w2 0#64
          hr13B hilt hhl9 hlE (by lia) hrdS72 hrdE' hrdQ' hW8 hW16 h48x ?hcont)
      ·
        rw [← hrbp] at hm
        first
          | (dsimp only [IndBand.bandMem, afterCall] at hm ⊢; xsep hm)
          | (simp only [IndBand.bandMem, afterCall] at hm ⊢; xsep hm)
          | (dsimp only [IndBand.bandMem] at hm ⊢; xnormt; xsep hm)
          | (xnormt; xsep hm)
          | xsep hm
      case hcont =>
        intro f
        xrunH hk
        have hSL1 : ShapeLive σ1.store a.a.p := shapeLive_ext (shapeLive_ext hlive hext) hext1
        obtain ⟨hdaN, hdaL⟩ := hdecl a.a.p.members[i] (List.getElem_mem hmi)
        have hdaL' : a.a.p.members[i].declared.lps = a.a.p.members[i].cvT.lps := by
          first
            | simpa [CValH.levelParams] using hdaL
            | exact hdaL
        obtain ⟨hcAll, hcNP, -, hcFl, hcIdx, hcCt⟩ :=
          ConLecheX86.Prove.F11.Blk.Part202.capsP_fields a.a.p i isRec nz (ms := a.a.p.members[i]) hmsi
        have hnpB : a.a.p.nP < 2 ^ 32 := by rw [← hNP]; exact (hi32 hdr 1).isLt
        have hniB : a.a.p.members[i].nIdx < 2 ^ 32 := by rw [← hEidx]; exact (hi32 en 1).isLt
        have hw1lo : (lo32 [G2.capsW0 (Link.Ind.blockCapsAtP a.a.p i isRec nz), IndBand.word1 w1 en,
              en.getD 3 0#64, G2.capsW3 (Link.Ind.blockCapsAtP a.a.p i isRec nz),
              midRt (envTier W K I hI hN) dl g,
              midRt (envTier W K I hI hN) dl g + BitVec.ofNat 64 (8 * aw.length),
              a.a.qws.getD (i + 1) 0#64, 0#64] 1).toNat = a.a.p.members[i].declared.name := by
          show (BitVec.setWidth 32 (IndBand.word1 w1 en)).toNat = _
          rw [IndBand.word1, putW2_lo, ConLecheX86.Prove.F11.Blk.IIns.shr0, hdaN]
          exact hEnm
        have hw1hi : (hi32 [G2.capsW0 (Link.Ind.blockCapsAtP a.a.p i isRec nz), IndBand.word1 w1 en,
              en.getD 3 0#64, G2.capsW3 (Link.Ind.blockCapsAtP a.a.p i isRec nz),
              midRt (envTier W K I hI hN) dl g,
              midRt (envTier W K I hI hN) dl g + BitVec.ofNat 64 (8 * aw.length),
              a.a.qws.getD (i + 1) 0#64, 0#64] 1).toNat = a.a.p.members[i].declared.type := by
          show (BitVec.setWidth 32 (IndBand.word1 w1 en >>> 32)).toNat = _
          rw [IndBand.word1, putW2_hi, ConLecheX86.Prove.F11.Blk.IIns.shr0]
          exact hEdty
        have hw2 : a.a.b.LpsL (en.getD 3 0#64) a.a.p.members[i].declared.lps := by
          rw [hdaL']; exact hElps
        let yc : IArgs (envTier W K I hI hN) G2.CmA :=
          ⟨a.S, a.B, EnvV.pushAll g.cs a.fe, x1, σ1, φ1, a.lo, a.lim, a.rb, rt1, a.rl,
            ⟨s.regs.r12.toBitVec,
             [G2.capsW0 (Link.Ind.blockCapsAtP a.a.p i isRec nz), IndBand.word1 w1 en,
              en.getD 3 0#64, G2.capsW3 (Link.Ind.blockCapsAtP a.a.p i isRec nz),
              midRt (envTier W K I hI hN) dl g,
              midRt (envTier W K I hI hN) dl g + BitVec.ofNat 64 (8 * aw.length),
              a.a.qws.getD (i + 1) 0#64, 0#64],
             .indInfo a.a.p.members[i].declared (Link.Ind.blockCapsAtP a.a.p i isRec nz),
             a.a.b, a.a.R,
             g.wrs ++ [(midRt (envTier W K I hI hN) dl g, aw)] ++
               [(midRt (envTier W K I hI hN) dl g + BitVec.ofNat 64 (8 * aw.length), cw)]⟩⟩
        refine Asm.crecPiece (W := W) (K := K) (I := I) (hI := hI) (hN := hN) (F := ?Fc) ?htgtc hCM yc
          ?hmemc ?h14c ?h15c ?hrdic ?hrsic rfl
          (ConLecheX86.Prove.F11.Blk.Part202.cInfoLive_ind_of (cvLiveN_declared hSL1 hdecl (List.getElem_mem hmi))
            (capsAtP_live hSL1 hmsi).1 (capsAtP_live hSL1 hmsi).2)
          rfl rfl hcFl hw1lo hw1hi (Or.inl hw2) rfl (by rw [hcNP]; exact hnpB) (by rw [hcIdx]; exact hniB)
          (ConLecheX86.Prove.F11.Blk.Part202.listIn_wr (by first | simp [yc] | (dsimp only [yc]; simp) | simp) hLaw)
          (ConLecheX86.Prove.F11.Blk.Part202.listIn_wr (by first | simp [yc] | (dsimp only [yc]; simp) | simp) hLcw)
          hrep1 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt)) hlim ?hneedc hroom1 ?hAc hka1 ?hraccc ?hxaccc
          ?hareac ?halc ?hdfc ?hretc ?hendc
        case htgtc => xtgt
        case h14c => first | (rw [h14]; exact hS) | exact hS
        case h15c => first | (rw [h15]; exact hB) | exact hB
        case hrdic => rw [ConLecheX86.Prove.F11.Blk.IIns.callEntry_rdi]; first | rfl | decide | simp
        case hrsic => rw [callEntry_rsi]
        case hneedc => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
        case hAc =>
          refine ⟨?_, hbtop⟩
          first
            | exact (And.left hrep1.2.2.1).rws_len
            | exact hrep1.2.2.1.rws_len
            | exact hrep1.2.2.1.rep.rws_len
            | exact hA0.1
        case hraccc => exact (hra.mono hrtle hroom'.le2).mono hrt1 hroom1.le2
        case hxaccc =>
          have hrl2 := hroom'.le2
          have hrl3 := hrtle
          refine ⟨?_, hxa.2.1, hxa.1, ?_⟩
          ·
            refine RdOK.within_wr hroomW ?_
            have hdwlen : yc.a.dw.length = 8 := rfl
            rw [hDoff, hdwlen]
            lia
          ·
            exact Part202.crec_xacc hroomW hdlrt hmrt hwrl hrt1e hroom1.le2
        case hareac => exact harea'
        case halc => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
        case hdfc => first | rfl | exact hdf
        case hmemc =>
          have hinH : InRO a.a.R s.regs.rbx.toBitVec hdr := by rw [hrbx]; exact hinS
          have hinE' : InRO a.a.R (IndBand.entA hdr i) en := by rw [hEa]; exact hinE
          exact band_hmemc (y := yc) (Q1 := s.regs.rbp.toBitVec ↦₆₄* a.a.qws)
            (Q2 := ((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
              ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec))
            (Q3 := (s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 isRec.toNat) ∗
              ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ dl) ∗
              ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ c0) ∗
              ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ c1) ∗
              ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ c2))
            (Q4 := dl ↦₆₄* List.take (1 + 8 * i) g.dws)
            (Q5 := (s.regs.r12.toBitVec + 64#64) ↦₆₄* List.drop (9 + 8 * i) g.dws)
            (F := F) rfl rfl hinH hinE' hwrl
        case hendc =>
          intro ra' a' s' hg' hm'
          refine Runs.done (Or.inl (installIC.out_end_of (envTier W K I hI hN) hg' ?_ ?_ hkept ?_))
          · rw [F7.callEntry_r14]; exact h14
          · rw [F7.callEntry_r15]; exact h15
          · repeat (first
              | exact hm'
              | exact any_frame' hm'
              | replace hm' := any_absorb' hm')
        case hretc =>
          intro s2 x2 φ2 rt2 hrep2 hgeo2 hka2 hφ2 hpk2 hrt2 hroom2 hCR2
          delta IAt cmSig
          dsimp only
          refine wpS_pure_r4 (fun hrt2e => ?_)
          subst hrt2e
          have hSL2 : ShapeLive σ1.store a.a.p := hSL1
          refine Asm.ovlPiece (W := W) (K := K) (I := I) (hI := hI) (hN := hN)
            (F := (yc.a.D ↦₆₄* yc.a.dw ∗ yc.a.b.cells ∗ ROCells yc.a.R ∗ WRCells yc.a.W) ∗
              (s.regs.rbp.toBitVec ↦₆₄* a.a.qws) ∗
              (((s.regs.rsp.toBitVec + 72#64) ↦₆₄ ra.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
                ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ t.regs.r13.toBitVec)) ∗
              ((s.regs.rsp.toBitVec ↦₆₄ BitVec.ofNat 64 isRec.toNat) ∗
                ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ dl) ∗
                ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ c0) ∗
                ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ c1) ∗
                ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ c2)) ∗
              (dl ↦₆₄* List.take (1 + 8 * i) g.dws) ∗
              ((s.regs.r12.toBitVec + 64#64) ↦₆₄* List.drop (9 + 8 * i) g.dws) ∗ F) hOP
            (⟨a.S, a.B, EnvV.pushAll g.cs a.fe, x2, σ1, φ2, a.lo, a.lim, a.rb, rt2, a.rl,
              ⟨(afterCall { s with regs := _, status := f } s2).noMem.regs.rax.toBitVec,
               .indInfo a.a.p.members[i].declared (Link.Ind.blockCapsAtP a.a.p i isRec nz)⟩⟩ :
              IArgs (envTier W K I hI hN) G2.OvA)
            rfl ?hmemo ?h14o ?h15o
            (ovlPush_regs_former hrep2.1.wf hSL2 hdecl hmsi).1
            (ovlPush_regs_former hrep2.1.wf hSL2 hdecl hmsi).2
            hCR2 hrep2 (Nat.le_trans hφ2 (Nat.le_trans hφ1 (Nat.le_trans hφ hφt))) hlim ?hneedo
            hroom2 hka2 ?hracco ?hareao ?halo ?hdfo ?hreto ?hendo
          case h14o => first | (rw [h14]; exact hS) | exact hS
          case h15o => first | (rw [h15]; exact hB) | exact hB
          case hneedo => show a.lo.toNat + nc + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
          case hracco => exact ((hra.mono hrtle hroom'.le2).mono hrt1 hroom1.le2).mono hrt2 hroom2.le2
          case hareao => exact harea'
          case halo => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
          case hdfo => first | rfl | exact hdf
          case hmemo =>
            first
              | xent
              | (dsimp only [IAt]; xent)
              | (dsimp only [IAt]; xnormt; xent)
          case hendo =>
            intro ra' a' s' hg' hm'
            refine Runs.done (Or.inl (installIC.out_end_of (envTier W K I hI hN) hg' ?_ ?_ hkept ?_))
            · rw [F7.callEntry_r14]; exact h14
            · rw [F7.callEntry_r15]; exact h15
            · repeat (first
                | exact hm'
                | exact any_frame' hm'
                | replace hm' := any_absorb' hm')
          case hreto =>
            intro s3 x3 φ3 rt3 hrep3 hgeo3 hka3 hφ3 hpk3 hrt3 hroom3 hrt3e
            subst hrt3e
            xrunH hk
            refine indBE_exit (FA := FA) (nd := nd)
              (r13 := s.regs.r13.toBitVec) (r12 := s.regs.r12.toBitVec) (φ' := φ3)
              (NW := [G2.capsW0 (Link.Ind.blockCapsAtP a.a.p i isRec nz), IndBand.word1 w1 en,
                en.getD 3 0#64, G2.capsW3 (Link.Ind.blockCapsAtP a.a.p i isRec nz),
                midRt (envTier W K I hI hN) dl g,
                midRt (envTier W K I hI hN) dl g + BitVec.ofNat 64 (8 * aw.length),
                a.a.qws.getD (i + 1) 0#64, 0#64])
              hok hbnd hik2 hcsl hIR hFT hσf
              (blockCapsAt_unbump_tier (envTier W K I hI hN) a.a.p i isRec g.cs.length
                (by rw [← hσf]; exact hCA0))
              (congrArg (@IndCtx.bumpGen RState (envTier W K I hI hN).I)
                (blockCapsAt_state_eq_tier (envTier W K I hI hN) hCA0))
              rfl
              (by first | (rw [hfmd]; exact hrep3) | (rw [hfmd] at *; exact hrep3) | exact hrep3)
              (ConLecheX86.F2.Prove.F11.IGeom.trans _ (ConLecheX86.F2.Prove.F11.IGeom.trans _ hgeo1 hgeo2) hgeo3) hka3
              (by rw [(envTier W K I hI hN).bumpGen_eq]; exact hext1)
              (by
                have e3 : φ3 ≤ φ2 := hφ3
                have e2 : φ2 ≤ φ1 := hφ2
                have e1 : φ1 ≤ g.φ := hφ1
                lia)
              (by
                have hbump : σ1.store.Ext (@IndCtx.bumpGen RState (envTier W K I hI hN).I σ1).store := by
                  rw [(envTier W K I hI hN).bumpGen_eq]; exact ConLecheX86.Model.Store.Ext.refl _
                exact ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 hbump
                  (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext1 (ConLecheX86.Model.Store.Ext.refl _) hext1_pk hpk2)
                  hpk3)
              (by rw [hrt1e]) hroom3
              ?hnew ?hregs3 ?hrbp3 ?hr13c ?hr12c ?hr13d ?hr12d ?hM3
            case hnew =>
              rw [hfmd]
              have hmg : a.a.p.members.getD i default = a.a.p.members[i] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmi]
                rfl
              refine ⟨ConLecheX86.Prove.F11.Blk.Part202.descAtG_ind_of rfl rfl hcFl hw1lo hw1hi (Or.inl hw2) rfl
                (by rw [hcNP]; exact hnpB) (by rw [hcIdx]; exact hniB)
                (ConLecheX86.Prove.F11.Blk.Part202.listIn_wr (by simp [midWR, indNext]) hLaw)
                (ConLecheX86.Prove.F11.Blk.Part202.listIn_wr (by simp [midWR, indNext]) hLcw), ?_⟩
              have htq := htqe i (by rw [htbl]; exact hmi)
              have hgt : g.tbs[i] = g.tbs.getD i none := by
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show i < g.tbs.length by rw [htbl]; exact hmi)]
                rfl
              rw [hgt] at htq
              cases hts : g.tbs.getD i none with
              | none =>
                rw [hts] at htq
                show a.a.qws.getD (i + 1) 0#64 = 0#64
                rw [show i + 1 = 1 + i from by lia]
                exact htq
              | some tb =>
                rw [hts] at htq
                obtain ⟨hTnm, hTlv, hTnp, o, hToff, hTo1, hTo2, hTab⟩ := htq
                obtain ⟨hTwl, hTc, hTnf, hTp, hTbs, hTbd⟩ := hTab
                have hlen : min (2 + (tb.numFields + 1) / 2) (a.a.qws.length - o)
                    = 2 + (tb.numFields + 1) / 2 := by
                  have h := hTwl
                  rw [List.length_take, List.length_drop, tabWords_eq] at h
                  exact h
                have hTo2' : o + (2 + (tb.numFields + 1) / 2) ≤ a.a.qws.length := by
                  rw [tabWords_eq] at hTo2; exact hTo2
                have htw2 : 2 ≤ Tbl.tabWords tb.numFields := by
                  show 2 ≤ 2 + (tb.numFields + 1) / 2
                  lia
                have hq1 : i + 1 = 1 + i := by lia
                have h6 : a.a.qws.getD (i + 1) 0#64 = a.a.q + BitVec.ofNat 64 (8 * o) := by
                  rw [hq1]; exact hToff
                have hne0 : a.a.qws.getD (i + 1) 0#64 ≠ 0#64 := by
                  rw [h6]
                  intro h0
                  have h1 : (a.a.q + BitVec.ofNat 64 (8 * o)).toNat = 0 := by rw [h0]; rfl
                  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
                  have h2 := a.a.q.isLt
                  lia
                refine ⟨hne0, (a.a.qws.drop o).take (Tbl.tabWords tb.numFields), ?_, ?_, ?_, ?_, ?_,
                  hTbs, ?_, ?_, ?_⟩
                ·
                  refine Or.inr (Or.inr ⟨(a.a.q, a.a.qws), by simp [midWR, indNext], o, ?_, ?_, ?_⟩)
                  · exact h6
                  ·
                    show o + ((a.a.qws.drop o).take (Tbl.tabWords tb.numFields)).length
                      ≤ a.a.qws.length
                    rw [List.length_take, List.length_drop, tabWords_eq]
                    lia
                  · rw [List.length_take, List.length_drop]
                    congr 1
                    lia
                · show ((a.a.qws.drop o).take (Tbl.tabWords tb.numFields)).length = _
                  rw [List.length_take, List.length_drop]
                  show min (Tbl.tabWords tb.numFields) (a.a.qws.length - o) = 2 + (tb.numFields + 1) / 2
                  show min (2 + (tb.numFields + 1) / 2) (a.a.qws.length - o) = _
                  exact hlen
                ·
                  rw [store_fld_lo32]; exact hTc
                ·
                  rw [store_fld_hi32]; exact hTnf
                ·
                  show _ / 2 ^ 0 % 2 ^ 32 = tb.numParams
                  rw [Nat.pow_zero, Nat.div_one, hTp, hTnp]
                  exact Nat.mod_eq_of_lt hnpB
                ·
                  intro j hj
                  rw [← hTbd j hj]
                  exact u32At_half _ j
                · first | exact hTnm | (rw [hmg] at hTnm; exact hTnm) | (rw [hmg]; exact hTnm)
                ·
                  have hlps' : a.a.p.members[i].cvT.lps = a.a.p.lps := by
                    first
                      | simpa [CValH.levelParams] using hlpsA a.a.p.members[i] (List.getElem_mem hmi)
                      | exact hlpsA a.a.p.members[i] (List.getElem_mem hmi)
                      | simpa [CValH.levelParams] using hlpsA.1 a.a.p.members[i] (List.getElem_mem hmi)
                      | exact hlpsA.1 a.a.p.members[i] (List.getElem_mem hmi)
                  show tb.levelParams = a.a.p.members[i].declared.lps
                  rw [hdaL', hlps']
                  exact hTlv
            case hregs3 =>
              refine ⟨htsp, hrbx, h14, h15, hS, hB, ?_, hkept, ⟨s0, hs0, hargs, hacc⟩, halg⟩
              first
                | exact hdf
                | (show _ = false; exact hdf)
                | (dsimp only [afterCall]; exact hdf)
                | simpa [afterCall] using hdf
            case hrbp3 => first | exact hrbp | (show _ = _; rw [hrbp])
            case hr13c => exact hr13
            case hr12c => exact hr12
            case hr13d => first | rfl | (show _ = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
            case hr12d => first | rfl | (show _ = _; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
            case hM3 =>
              intro m hm
              refine ⟨c0, c1, c2, ?_⟩
              dsimp only [indAfterMem, ConLecheX86.Prove.F11.Blk.IIns.slotsInd, ConLecheX86.Prove.F11.Blk.IIns.Saved]
              rw [iAt_unfold] at hm
              dsimp only at hm
              dsimp only [yc] at hm
              have hsub8 : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
                simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
                have := s.regs.rsp.toBitVec.isLt
                lia
              rw [hr12, hrbp] at hm
              simp only [pointsToWords64_cons, pointsToWords64_nil, SepProp.sepConj_emp] at hm ⊢
              rw [memRegion_split_below (n := 8) (by lia)] at hm
              rw [hsub8]
              xnorm_at hm
              rw [ConLecheX86.Prove.F11.Blk.Part202.wrCells_append] at hm
              rw [ConLecheX86.Prove.F11.Blk.Part202.wrCells_append] at hm
              rw [← ConLecheX86.Prove.F11.Blk.IIns.wrLay_cells _ _ _ hwrl] at hm
              rw [dl_tail_addr] at hm
              simp only [WRCells, SepProp.sepConj_emp] at hm
              xnormt
              xsep hm
