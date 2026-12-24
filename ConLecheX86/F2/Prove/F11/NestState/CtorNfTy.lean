import ConLecheX86.F2.Prove.F11.NestState.CtorNfCuts
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.Prove.Env.Halves
import ConLecheX86.F2.Prove.F11.NestN.NctxRoom
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.Code.IbTargetK53
import ConLecheX86.F2.Prove.F11.G4T.K53Erase
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.Contracts2
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.NestN.NctxCode
import ConLecheX86.F2.Prove.F11.NestN.NctxForms
import ConLecheX86.F2.Prove.F11.NestState.CtorNfC
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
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
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F11
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)

namespace ConLecheX86.F2.Prove.F11.NestSt.CtorNf
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.NestSt ConLecheX86.Prove.F11.NestSt.CtorNf

open_if_ns ConLecheX86.Prove.F11.Replace
open_if_ns ConLecheX86.F2.Prove.F11.Replace
open ConLecheX86.Prove.F11.Nest (NctxFix ProgRO FrameCells NFrame NsCells NsAcc NfsChain KChain)
open ConLecheX86.Prove.F11.NestState.Code
open ConLecheX86.F2.Prove.F11.G4T.K53Erase (mapM_take_succ mapM_take_zero ibList_snoc round8_le le_round8 round8_mod
  words64_region hsRO_intro wpS_sepExists wpS_pureL region40)

variable (T : TierI) [XHost]

/-! ## Helpers of `r_ty` -/

omit [XHost] in
theorem nfs_push_reverse (a : Array NestCtorNf) (n : NestCtorNf) :
    (a.push n).toList.reverse = n :: a.toList.reverse := by
  rw [Array.toList_push, List.reverse_append]; rfl

omit [XHost] in
theorem sat_freeze1 {Own Lent R : SepProp} {m : Mem 64} (hl : Lends Own Lent) (h : m ⊨ Own ∗ R) :
    m ⊨ Lent ∗ R := by
  have h1 : m ⊨ (Own ∗ emp) ∗ R := by rw [sepConj_emp]; exact h
  obtain ⟨R'', hstart, hback, -⟩ := Lend.core hl h1
  have h2 := hback m (Lent ∗ emp) hstart
  rwa [sepConj_emp] at h2

omit [XHost] in
/-- Two adjacent u32 cells are one word, the first its low half. -/
theorem join_u32 (a b : BitVec 64) (hb : b = a + 4#64) (lo hi : BitVec 32) (Z : SepProp) :
    ((a ↦₃₂ lo) ∗ ((b ↦₃₂ hi) ∗ Z)) = ((a ↦₆₄ (hi ++ lo)) ∗ Z) := by
  rw [pointsTo64_halves, Env.Halves.extract_lo, Env.Halves.extract_hi, hb, sepConj_assoc]

omit [XHost] in
/-- The low half of the joined NFS word 1 (`NFS_CTOR`). -/
theorem lo_join (f : BitVec 64) (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 32 f ++ BitVec.ofNat 32 n)).toNat = n := by
  rw [BitVec.toNat_setWidth, Env.Halves.append_toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  lia

omit [XHost] in
/-- The high half of the joined NFS word 1 (`NFS_LVLS`). -/
theorem hi_join (f : BitVec 64) (n u : Nat) (hu : u < 2 ^ 32) (hf : f.toNat = u) :
    (BitVec.setWidth 32 ((BitVec.setWidth 32 f ++ BitVec.ofNat 32 n) >>> 32)).toNat = u := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Env.Halves.append_toNat, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  lia

omit [XHost] in
/-- A u32 zero-extended and read back as u32 (`movl %eax, %eax`, then `NFS_TY`). -/
theorem lo_zext (r : BitVec 64) (v : Nat) (hv : v < 2 ^ 32) (h : r.toNat = v) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 r))).toNat = v := by
  simp only [BitVec.toNat_setWidth]
  lia

/-- The hole map's record owned at `M` (`ib_replace_fvars`' argument) is 40 bytes, and read-only views. -/
theorem fvOwn_hole_region (M : BitVec 64) (ctx : NestCtx) (prog : List NestHole) (n : Nat) :
    Rfv.FvOwn M (.holeImg ctx prog n) ⊢ memRegion M 40 ∗ anyHeap := by
  simp only [Rfv.FvOwn]
  refine sepExists_elim fun mw => pure_elim fun ⟨hl, _, _, _⟩ => ?_
  have h := words64_region M mw (by lia)
  rw [hl] at h
  exact sepConj_mono h (entails_anyHeap _)

omit [XHost] in
theorem mr_split {a c : BitVec 64} (i j : Nat) (hc : c = a + BitVec.ofNat 64 i) (h : i + j ≤ 2 ^ 64) :
    memRegion a (i + j) = memRegion a i ∗ memRegion c j := by
  rw [hc]; exact memRegion_split a i j h

omit [XHost] in
/-- The 88-byte frame of `ib_nest_ctor_nf` below its return address, as its slots. -/
theorem frame88 {lo b : BitVec 64} (h1 : lo.toNat ≤ b.toNat) (h2 : b.toNat + 88 < 2 ^ 64) :
    memRegion lo ((b + 88#64).toNat - lo.toNat) =
      memRegion b 40 ∗ (memRegion (b + 40#64) 8 ∗ (memRegion (b + 48#64) 8 ∗ (memRegion (b + 56#64) 8 ∗
        (memRegion (b + 64#64) 8 ∗ (memRegion (b + 72#64) 8 ∗ (memRegion (b + 80#64) 8 ∗
          memRegion lo (b.toNat - lo.toNat))))))) := by
  have hb : (b + 88#64).toNat = b.toNat + 88 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have e0 : b = lo + BitVec.ofNat 64 (b.toNat - lo.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := lo.isLt; lia
  rw [hb, show b.toNat + 88 - lo.toNat = (b.toNat - lo.toNat) + 88 by lia,
    mr_split (c := b) _ 88 e0 (by lia), sepConj_comm]
  rw [show memRegion b 88 = memRegion b 40 ∗ memRegion (b + 40#64) 48 from mr_split 40 48 rfl (by lia),
    show memRegion (b + 40#64) 48 = memRegion (b + 40#64) 8 ∗ memRegion (b + 48#64) 40 from
      mr_split 8 40 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia),
    show memRegion (b + 48#64) 40 = memRegion (b + 48#64) 8 ∗ memRegion (b + 56#64) 32 from
      mr_split 8 32 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia),
    show memRegion (b + 56#64) 32 = memRegion (b + 56#64) 8 ∗ memRegion (b + 64#64) 24 from
      mr_split 8 24 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia),
    show memRegion (b + 64#64) 24 = memRegion (b + 64#64) 8 ∗ memRegion (b + 72#64) 16 from
      mr_split 8 16 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia),
    show memRegion (b + 72#64) 16 = memRegion (b + 72#64) 8 ∗ memRegion (b + 80#64) 8 from
      mr_split 8 8 (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)]
  simp only [sepConj_assoc]

/-- The FRAME closed again from its opened cells. -/
theorem fc_intro {x : IArgs T NfA} {fw : List (BitVec 64)} {dsw : List (BitVec 32)} (hf : FrameOK T x fw dsw) :
    (x.a.F ↦₆₄* fw) ∗ ((pointsToWords32RO (fw.getD 4 0#64) dsw) ∗ (HsRO (fw.getD 6 0#64) x.a.fr.names ∗
      (HsRO (fw.getD 8 0#64) x.a.fr.holes ∗ Rfv.FvOwn (x.a.F + 88#64) (.keyMap x.a.fr.ds x.a.fr.holes)))) ⊢
    FrameCells x.a.F x.a.C x.a.P x.a.fr := by
  refine Entails.sepExists_right fw (entails_trans ?_ (pure_intro ⟨hf.len, hf.w0, hf.w1, hf.w2, hf.w3, hf.w5,
    hf.w7, hf.hl, hf.w9, hf.w10, hf.rd⟩))
  exact sepConj_mono_right (sepConj_mono_left (hsRO_intro hf.dsEq hf.dsRd))

/-- The state words after the push: the new NFS cell at `h` (frozen) heads the chain, the count one more. -/
theorem ns_push_intro {C kh ah h nh nn w1 w3 w4 : BitVec 64} {ns : NestState} {nf : NestCtorNf}
    {ws : List (BitVec 32)}
    (hn : (nn + 1#64).toNat = ns.ctorNfs.size + 1) (hh : h ≠ 0#64)
    (hok : NfsOK nf [nh, w1, h + 40#64, w3, w4]) (hrd : RdOK h 40)
    (hws : ws.map BitVec.toNat = nf.ds) (hwr : RdOK (h + 40#64) (4 * ws.length)) :
    ((C + 88#64) ↦₆₄ kh) ∗ (((C + 96#64) ↦₆₄ ah) ∗ (((C + 104#64) ↦₆₄ h) ∗ (((C + 112#64) ↦₆₄ (nn + 1#64)) ∗
      (KChain kh ns.keys.toList.reverse ∗ (KChain ah ns.active ∗
      ((h ↦₆₄ᵣ nh) ∗ (((h + 8#64) ↦₆₄ᵣ w1) ∗ (((h + 16#64) ↦₆₄ᵣ (h + 40#64)) ∗ (((h + 24#64) ↦₆₄ᵣ w3) ∗
      (((h + 32#64) ↦₆₄ᵣ w4) ∗
      ((pointsToWords32RO (h + 40#64) ws) ∗ NfsChain nh ns.ctorNfs.toList.reverse))))))))))) ⊢
    NsCells C { ns with ctorNfs := ns.ctorNfs.push nf } := by
  refine Entails.sepExists_right kh (Entails.sepExists_right ah (Entails.sepExists_right h
    (Entails.sepExists_right (nn + 1#64) ?_)))
  refine entails_trans ?_ (pure_intro (show (nn + 1#64).toNat = (ns.ctorNfs.push nf).size by
    rw [Array.size_push]; exact hn))
  show _ ⊢ _ ∗ (_ ∗ (_ ∗ (_ ∗ (KChain kh ns.keys.toList.reverse ∗ (KChain ah ns.active ∗
    NfsChain h (ns.ctorNfs.push nf).toList.reverse)))))
  rw [nfs_push_reverse, NfsChain]
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right ?_)))))
  refine Entails.sepExists_right [nh, w1, h + 40#64, w3, w4] (entails_trans ?_ (pure_intro ⟨hh, hok, hrd⟩))
  simp only [pointsToWords64RO_cons, pointsToWords64RO_nil, List.getD_cons_zero, List.getD_cons_succ,
    sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (hsRO_intro hws hwr))))))

omit [XHost] in
/-- The shape of the return's memory with the room kept: the FRAME and the state words
closed, the new cell's padding `PAD` turned into the room's growth `RB` beside the state words (`nsOutR`). -/
theorem post_shapeR {MR K W I FCb FC NF PR NSb NS PAD RB ML R : SepProp} (h1 : FCb ⊢ FC) (h2 : NSb ⊢ NS)
    (h3 : NSb ∗ PAD ⊢ NSb ∗ RB) :
    MR ∗ ((K ∗ (W ∗ (I ∗ ((FCb ∗ (NF ∗ PR)) ∗ ((NSb ∗ PAD) ∗ ML))))) ∗ R) ⊢
      MR ∗ ((K ∗ (W ∗ (I ∗ ((FC ∗ (NF ∗ PR)) ∗ ((NS ∗ RB) ∗ ML))))) ∗ R) :=
  sepConj_mono_right (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (sepConj_mono_left h1) (sepConj_mono_left (entails_trans h3 (sepConj_mono_left h2))))))))

/-- **The new NFS cell's bytes as the room's growth**: the cell's five read-only words and
its read-only `ds` list are held twice (`Lend.dup`), once for the state's chain and once, with the padding after
the list, as `RoomBytes` of the whole block `[h, h + round8 (40 + 4 n))` the one `ib_alloc` gave. -/
theorem cell_room_dup (h nh w1 w3 w4 : BitVec 64) (ws : List (BitVec 32)) (n : Nat) (hn : ws.length = n)
    (hfit : h.toNat + round8 (40 + 4 * n) ≤ 2 ^ 64) :
    ((h ↦₆₄ᵣ nh) ∗ (((h + 8#64) ↦₆₄ᵣ w1) ∗ (((h + 16#64) ↦₆₄ᵣ (h + 40#64)) ∗ (((h + 24#64) ↦₆₄ᵣ w3) ∗
      (((h + 32#64) ↦₆₄ᵣ w4) ∗ pointsToWords32RO (h + 40#64) ws))))) ∗
      memRegion (h + BitVec.ofNat 64 (40 + 4 * n)) (round8 (40 + 4 * n) - (40 + 4 * n)) ⊢
    ((h ↦₆₄ᵣ nh) ∗ (((h + 8#64) ↦₆₄ᵣ w1) ∗ (((h + 16#64) ↦₆₄ᵣ (h + 40#64)) ∗ (((h + 24#64) ↦₆₄ᵣ w3) ∗
      (((h + 32#64) ↦₆₄ᵣ w4) ∗ pointsToWords32RO (h + 40#64) ws))))) ∗ RoomBytes h (round8 (40 + 4 * n)) := by
  have hro : ROPlain ((h ↦₆₄ᵣ nh) ∗ (((h + 8#64) ↦₆₄ᵣ w1) ∗ (((h + 16#64) ↦₆₄ᵣ (h + 40#64)) ∗
      (((h + 24#64) ↦₆₄ᵣ w3) ∗ (((h + 32#64) ↦₆₄ᵣ w4) ∗ pointsToWords32RO (h + 40#64) ws))))) :=
    (ROPlain.pointsTo64RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
      ((ROPlain.pointsTo64RO _ _).sepConj ((ROPlain.pointsTo64RO _ _).sepConj
        (F2.Prove.F11.NestN.NctxRet.roPlain_words32RO _ _)))))
  have hr8 := le_round8 (40 + 4 * n)
  have hl := h.isLt
  refine entails_trans (sepConj_mono_left (Lend.dup hro))
    (entails_trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right ?_))
  have hw : 4 * ws.length ≤ 2 ^ 64 := by lia
  have hcells := sepConj_mono (roomBytes_of_word64RO h nh) (sepConj_mono (roomBytes_of_word64RO (h + 8#64) w1)
    (sepConj_mono (roomBytes_of_word64RO (h + 16#64) (h + 40#64)) (sepConj_mono (roomBytes_of_word64RO (h + 24#64) w3)
      (sepConj_mono (roomBytes_of_word64RO (h + 32#64) w4)
        (F2.Prove.F11.NestN.NctxRet.roomBytes_of_words32RO ws (h + 40#64) hw)))))
  refine entails_trans (sepConj_mono hcells (memRegion_entails_roomBytes _ _)) ?_
  rw [hn]
  have J := F2.Prove.F11.NestN.NctxRet.roomBytes_join
  have j5 := J (h + 32#64) (h + 40#64) 8 (4 * n) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
  have j4 := J (h + 24#64) (h + 32#64) 8 (8 + 4 * n) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
  have j3 := J (h + 16#64) (h + 24#64) 8 (8 + (8 + 4 * n)) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
  have j2 := J (h + 8#64) (h + 16#64) 8 (8 + (8 + (8 + 4 * n))) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
  have j1 := J h (h + 8#64) 8 (8 + (8 + (8 + (8 + 4 * n)))) (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (by lia)
  have e40 : 8 + (8 + (8 + (8 + (8 + 4 * n)))) = 40 + 4 * n := by lia
  rw [e40] at j1
  have j0 := J h (h + BitVec.ofNat 64 (40 + 4 * n)) (40 + 4 * n) (round8 (40 + 4 * n) - (40 + 4 * n)) rfl
    (by lia)
  rw [show 40 + 4 * n + (round8 (40 + 4 * n) - (40 + 4 * n)) = round8 (40 + 4 * n) by lia] at j0
  refine entails_trans (sepConj_mono_left ?_) j0
  exact entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right j5)))) <|
    entails_trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right j4))) <|
      entails_trans (sepConj_mono_right (sepConj_mono_right j3)) <|
        entails_trans (sepConj_mono_right j2) j1

/-- The state words after the push with the new cell's padding: the cell held twice, its bytes and the padding
the room's growth `RoomBytes h k`, `k` the whole block. -/
theorem ns_push_room {C kh ah h nh nn w1 w3 w4 : BitVec 64} {ns : NestState} {ws : List (BitVec 32)} {n k : Nat}
    (hn : ws.length = n) (hfit : h.toNat + round8 (40 + 4 * n) ≤ 2 ^ 64) (hk : k = round8 (40 + 4 * n)) :
    (((C + 88#64) ↦₆₄ kh) ∗ (((C + 96#64) ↦₆₄ ah) ∗ (((C + 104#64) ↦₆₄ h) ∗ (((C + 112#64) ↦₆₄ (nn + 1#64)) ∗
      (KChain kh ns.keys.toList.reverse ∗ (KChain ah ns.active ∗
      ((h ↦₆₄ᵣ nh) ∗ (((h + 8#64) ↦₆₄ᵣ w1) ∗ (((h + 16#64) ↦₆₄ᵣ (h + 40#64)) ∗ (((h + 24#64) ↦₆₄ᵣ w3) ∗
      (((h + 32#64) ↦₆₄ᵣ w4) ∗
      ((pointsToWords32RO (h + 40#64) ws) ∗ NfsChain nh ns.ctorNfs.toList.reverse)))))))))))) ∗
      memRegion (h + BitVec.ofNat 64 (40 + 4 * n)) (round8 (40 + 4 * n) - (40 + 4 * n)) ⊢
    (((C + 88#64) ↦₆₄ kh) ∗ (((C + 96#64) ↦₆₄ ah) ∗ (((C + 104#64) ↦₆₄ h) ∗ (((C + 112#64) ↦₆₄ (nn + 1#64)) ∗
      (KChain kh ns.keys.toList.reverse ∗ (KChain ah ns.active ∗
      ((h ↦₆₄ᵣ nh) ∗ (((h + 8#64) ↦₆₄ᵣ w1) ∗ (((h + 16#64) ↦₆₄ᵣ (h + 40#64)) ∗ (((h + 24#64) ↦₆₄ᵣ w3) ∗
      (((h + 32#64) ↦₆₄ᵣ w4) ∗
      ((pointsToWords32RO (h + 40#64) ws) ∗ NfsChain nh ns.ctorNfs.toList.reverse)))))))))))) ∗
      RoomBytes h k := by
  subst hk
  refine entails_trans (show _ ⊢ ((((h ↦₆₄ᵣ nh) ∗ (((h + 8#64) ↦₆₄ᵣ w1) ∗ (((h + 16#64) ↦₆₄ᵣ (h + 40#64)) ∗
      (((h + 24#64) ↦₆₄ᵣ w3) ∗ (((h + 32#64) ↦₆₄ᵣ w4) ∗ pointsToWords32RO (h + 40#64) ws))))) ∗
      memRegion (h + BitVec.ofNat 64 (40 + 4 * n)) (round8 (40 + 4 * n) - (40 + 4 * n))) ∗
      (((C + 88#64) ↦₆₄ kh) ∗ (((C + 96#64) ↦₆₄ ah) ∗ (((C + 104#64) ↦₆₄ h) ∗ (((C + 112#64) ↦₆₄ (nn + 1#64)) ∗
      (KChain kh ns.keys.toList.reverse ∗ (KChain ah ns.active ∗ NfsChain nh ns.ctorNfs.toList.reverse))))))) by
    xent) ?_
  refine entails_trans (sepConj_mono_left (cell_room_dup h nh w1 w3 w4 ws n hn hfit)) ?_
  xent

end ConLecheX86.F2.Prove.F11.NestSt.CtorNf
