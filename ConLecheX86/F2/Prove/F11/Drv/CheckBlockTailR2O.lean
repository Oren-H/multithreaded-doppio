import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCuts
import ConLecheX86.Prove.F11.OutAll
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.StreamRecsCheck
import ConLecheX86.Prove.F11.Drv.ROCoh
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.BlockFold
import ConLecheX86.F2.Prove.Env.BlockLit
import ConLecheX86.F2.Prove.Env.BlockRep
import ConLecheX86.F2.Prove.Env.BlockView
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.Env.Frame
import ConLecheX86.F2.Prove.Env.InstallBlock
import ConLecheX86.F2.Prove.Env.InstallBlockV
import ConLecheX86.F2.Prove.Env.LitRes
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.F11.Blk.CrecMakeForms
import ConLecheX86.F2.Prove.F11.Blk.InstallForms
import ConLecheX86.F2.Prove.F11.Drv.BlockFlagsSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockSpec
import ConLecheX86.F2.Prove.F11.Drv.CheckBlockTailCode
import ConLecheX86.F2.Prove.F11.Drv.ConsRecsBareCode
import ConLecheX86.F2.Prove.F11.Drv.PushersSpec
import ConLecheX86.F2.Prove.F11.Drv.TailModel
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRulesShape
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierPos
import ConLecheX86.F2.Prove.F11.View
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

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11

namespace ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2O
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Drv

open_if_ns ConLecheX86.F2.Prove.F11.Drv
open ConLecheX86.Prove.F11.OutAll (doneE doneT oeCopy clear7 tmA doneE_length doneT_length doneE_getD OutRep OutV)

/-! ## 1. The store facts over `ruleOutAll` -/

theorem ruleOutAll_length (gs : List GE) : (ruleOutAll gs).length = gs.length := by
  simp only [ruleOutAll, List.length_map]

theorem ruleOutAll_getElem (gs : List GE) (j : Nat) (hj : j < gs.length) :
    (ruleOutAll gs)[j]'(by rw [ruleOutAll_length]; exact hj) =
      (gs[j].1, { gs[j].2.1 with ctors := [] }, []) := by
  simp only [ruleOutAll, List.getElem_map]

theorem mem_ruleOutAll {gs : List GE} {e : GE} (he : e ∈ ruleOutAll gs) :
    ∃ g ∈ gs, e = (g.1, { g.2.1 with ctors := [] }, []) := by
  simp only [ruleOutAll, List.mem_map] at he
  obtain ⟨g, hg, rfl⟩ := he
  exact ⟨g, hg, rfl⟩

/-- A class's handles stay live with its constructors dropped. -/
theorem tmLiveG_clear {st : Store} {M : TargetMajor} (h : Dgen.TmLiveG st M) :
    Dgen.TmLiveG st { M with ctors := [] } := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun c hc => by simp at hc, h7⟩

/-- **`ib_gen_rec_check`'s store facts hold of `ruleOutAll` of its answer.** -/
theorem genRes_ruleOutAll {st : Store} {gs : List GE} (h : Dgen.GenRes st gs) :
    Dgen.GenRes st (ruleOutAll gs) := by
  intro e he
  obtain ⟨g, hg, rfl⟩ := mem_ruleOutAll he
  obtain ⟨h1, h2, h3⟩ := h g hg
  exact ⟨h1, ⟨h2.1, fun x hx => by simp at hx⟩, tmLiveG_clear h3⟩

/-! ## The new chunks -/

/-- The new TMAJs' address after the new OUT of `n` entries at `top` (`OutAll.Args.T`). -/
abbrev newT (top : BitVec 64) (n : Nat) : BitVec 64 := top + BitVec.ofNat 64 (8 + 32 * n)

def newRx (top : BitVec 64) (n : Nat) (ows : List (BitVec 64)) (tms : List (List (BitVec 64))) (Ro : RO) : RO :=
  (top, BitVec.ofNat 64 n :: doneE ows (newT top n) n) :: (newT top n, doneT tms n) :: (0#64, []) :: Ro

theorem newRx_app (top : BitVec 64) (n : Nat) (ows : List (BitVec 64)) (tms : List (List (BitVec 64)))
    (Ro R : RO) :
    newRx top n ows tms Ro ++ R =
      (top, BitVec.ofNat 64 n :: doneE ows (newT top n) n) :: (newT top n, doneT tms n) :: (0#64, []) ::
        (Ro ++ R) := rfl

theorem sub_newRx {top : BitVec 64} {n : Nat} {ows : List (BitVec 64)} {tms : List (List (BitVec 64))}
    {Ro R : RO} : ∀ c ∈ Ro ++ R, c ∈ newRx top n ows tms Ro ++ R := by
  intro c hc
  rw [newRx_app]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))

/-! ## Records in the chunks -/

theorem inRO_mono {R R' : RO} (hs : ∀ c ∈ R, c ∈ R') {a : BitVec 64} {e : List (BitVec 64)} (h : InRO R a e) :
    InRO R' a e := by
  obtain ⟨c, hc, o, h1, h2, h3⟩ := h
  exact ⟨c, hs c hc, o, h1, h2, h3⟩

theorem lpsIn_mono {R R' : RO} (hs : ∀ c ∈ R, c ∈ R') {L : BitVec 64} {lps : List Handle} (h : LpsIn R L lps) :
    LpsIn R' L lps := by
  obtain ⟨lw, h1, h2⟩ := h
  exact ⟨lw, inRO_mono hs h1, h2⟩

theorem inRO_nil {R : RO} {a : BitVec 64} {e : List (BitVec 64)} (h : InRO R a e) : InRO R a [] := by
  obtain ⟨c, hc, o, h1, h2, -⟩ := h
  exact ⟨c, hc, o, h1, by simp only [List.length_nil]; omega, by simp⟩

theorem take_drop_eq {l e : List (BitVec 64)} {o : Nat} (hl : o + e.length ≤ l.length)
    (h : ∀ k, k < e.length → l.getD (o + k) 0#64 = e.getD k 0#64) : e = (l.drop o).take e.length := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]; omega
  · intro k hk1 hk2
    simp only [List.getElem_take, List.getElem_drop]
    have h' := h k hk1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
      List.getElem?_eq_getElem (by omega : o + k < l.length), Option.getD_some] at h'
    exact h'.symm

/-- A record at word `o` of a chunk, given word by word. -/
theorem inRO_chunk {R : RO} {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ R) {a : BitVec 64}
    {e : List (BitVec 64)} (o : Nat) (ha : a = c.1 + BitVec.ofNat 64 (8 * o)) (hl : o + e.length ≤ c.2.length)
    (h : ∀ k, k < e.length → c.2.getD (o + k) 0#64 = e.getD k 0#64) : InRO R a e :=
  ⟨c, hc, o, ha, hl, take_drop_eq hl h⟩

/-- A run of a record of the chunks (StreamKCheck's `InRO.run`). -/
theorem inRO_run {R : RO} {a : BitVec 64} {rec : List (BitVec 64)} (h : InRO R a rec) (i L : Nat)
    (hL : i + L ≤ rec.length) : InRO R (a + BitVec.ofNat 64 (8 * i)) ((rec.drop i).take L) := by
  obtain ⟨c, hc, o, rfl, hl, hr⟩ := h
  refine ⟨c, hc, o + i, ?_, ?_, ?_⟩
  · rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [List.length_take, List.length_drop]; omega
  · have hmin : min L (rec.length - i) = L := by omega
    simp only [List.length_take, List.length_drop, hmin]
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    by_cases hk : k < L
    · have hk2 : i + k < rec.length := by omega
      have e : rec[i + k]? = c.2[o + (i + k)]? := by
        conv => lhs; rw [hr]
        simp only [List.getElem?_take, List.getElem?_drop, hk2, ↓reduceIte]
      simp only [hk, ↓reduceIte, e, Nat.add_assoc]
    · simp only [hk, ↓reduceIte]

theorem getD_take_drop (l : List (BitVec 64)) (n m k : Nat) (hk : k < m) :
    ((l.drop n).take m).getD k 0#64 = l.getD (n + k) 0#64 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ↓reduceIte, List.getElem?_drop]

/-! ## The copies' words -/

theorem doneT_getD (tms : List (List (BitVec 64))) :
    ∀ i j k, j < i → k < 8 → (doneT tms i).getD (8 * j + k) 0#64 = (clear7 (tms.getD j [])).getD k 0#64
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, j, k, h, hk => by
    simp only [doneT]
    rcases Nat.lt_or_ge j i with hj | hj
    · rw [OutAll.getD_app_left (by rw [doneT_length]; omega)]; exact doneT_getD tms i j k hj hk
    · have e : j = i := by omega
      subst e
      rw [OutAll.getD_app_right (by rw [doneT_length]; omega), doneT_length]
      congr 1; omega

theorem clear7_length (w : List (BitVec 64)) : (clear7 w).length = 8 := rfl

theorem lo32_clear7_7 (w : List (BitVec 64)) : (lo32 (clear7 w) 7).toNat = 0 := by
  simp only [lo32, clear7, List.getD_cons_succ, List.getD_cons_zero, OutAll.setWidth_shl32, BitVec.toNat_ofNat]

theorem hi32_clear7_7 (w : List (BitVec 64)) : hi32 (clear7 w) 7 = hi32 w 7 := by
  simp only [hi32, clear7, List.getD_cons_succ, List.getD_cons_zero]
  apply BitVec.eq_of_toNat_eq
  have hx := (BitVec.setWidth 32 (w.getD 7 0#64 >>> 32)).isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow] at hx ⊢
  omega

/-- The new OUT's entry `j` in the chunks. -/
theorem inRO_copy {top : BitVec 64} {n : Nat} {ows : List (BitVec 64)} {tms : List (List (BitVec 64))} {Ro R : RO}
    {j : Nat} (hj : j < n) :
    InRO (newRx top n ows tms Ro ++ R) (top + BitVec.ofNat 64 (8 + 32 * j))
      (oeCopy ows (tmA (newT top n) j) j) := by
  rw [newRx_app]
  refine inRO_chunk (List.mem_cons_self ..) (1 + 4 * j) ?_ ?_ ?_
  · show top + BitVec.ofNat 64 (8 + 32 * j) = top + BitVec.ofNat 64 (8 * (1 + 4 * j))
    congr 2; omega
  · show 1 + 4 * j + 4 ≤ (BitVec.ofNat 64 n :: doneE ows (newT top n) n).length
    simp only [List.length_cons, doneE_length]; omega
  · intro k hk
    have hk4 : k < 4 := hk
    show (BitVec.ofNat 64 n :: doneE ows (newT top n) n).getD (1 + 4 * j + k) 0#64 = _
    rw [show 1 + 4 * j + k = (4 * j + k) + 1 by omega, OutAll.getD_cons1, doneE_getD ows _ n j k hj hk4]

/-- The new TMAJ `j` in the chunks. -/
theorem inRO_tcopy {top : BitVec 64} {n : Nat} {ows : List (BitVec 64)} {tms : List (List (BitVec 64))}
    {Ro R : RO} {j : Nat} (hj : j < n) :
    InRO (newRx top n ows tms Ro ++ R) (tmA (newT top n) j) (clear7 (tms.getD j [])) := by
  rw [newRx_app]
  refine inRO_chunk (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (8 * j) ?_ ?_ ?_
  · show newT top n + BitVec.ofNat 64 (64 * j) = newT top n + BitVec.ofNat 64 (8 * (8 * j))
    congr 2; omega
  · show 8 * j + (clear7 (tms.getD j [])).length ≤ (doneT tms n).length
    rw [clear7_length, doneT_length]; omega
  · intro k hk
    rw [clear7_length] at hk
    exact doneT_getD tms n j k hj hk

/-- The empty chunk's run at 0. -/
theorem inRO_zero {top : BitVec 64} {n : Nat} {ows : List (BitVec 64)} {tms : List (List (BitVec 64))}
    {Ro R : RO} : InRO (newRx top n ows tms Ro ++ R) 0#64 [] := by
  rw [newRx_app]
  exact ⟨(0#64, []), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), 0, rfl,
    Nat.le_refl _, rfl⟩

/-! ## 2. The new OUT is the recs check's OUT of `ruleOutAll gs` -/

/-- **What the copy needs of the old OUT's words `ows` and TMAJ words `tms`**, per entry `j`: the type in
`OE_TYPE` (word `1 + 4 j`, high half), the level parameters at `OE_LPS` (word `2 + 4 j`), the TMAJ's member field,
its CS address a point of the chunks. -/
def OutWords (R : RO) (gs : List GE) (ows : List (BitVec 64)) (tms : List (List (BitVec 64))) : Prop :=
  ∀ j (hj : j < gs.length), (hi32 ows (1 + 4 * j)).toNat = gs[j].1.type ∧
    LpsIn R (ows.getD (2 + 4 * j) 0#64) gs[j].1.levelParams ∧ TmMemberS gs[j].2.1 (tms.getD j []) ∧
    InRO R (tmCtorsS (tms.getD j [])) []

/-- **The new OUT is a `RecsIn` of `ruleOutAll gs`**, from the old words' facts `OutWords`. -/
theorem newOut_recsIn_of {R Ro : RO} {b : Blk} {p1 top : BitVec 64} {p : BlockShape} {gs : List GE}
    {ows : List (BitVec 64)} {tms : List (List (BitVec 64))}
    (hs : ShapeRd R b p1 p) (hw : OutWords (Ro ++ R) gs ows tms) (hn : gs.length < 2 ^ 64) :
    RecsIn (newRx top gs.length ows tms Ro ++ R) p1 top p.recs (ruleOutAll gs) := by
  obtain ⟨hdr, mw, cw, hsi, -⟩ := hs
  have hsub : ∀ c ∈ Ro ++ R, c ∈ newRx top gs.length ows tms Ro ++ R := sub_newRx
  refine ⟨hdr, BitVec.ofNat 64 gs.length :: doneE ows (newT top gs.length) gs.length, InRO.app hsi.hdrIn _,
    hsi.hlen, hsi.nr, fun j hj => RsIn.app (hsi.recs j hj) _, ?_, ?_, ?_, ?_⟩
  · rw [newRx_app]
    exact ⟨_, List.mem_cons_self .., 0, by simp, by simp, by simp⟩
  · simp only [List.length_cons, doneE_length, ruleOutAll_length]; omega
  · simp only [List.getD_cons_zero, BitVec.toNat_ofNat, ruleOutAll_length]; exact Nat.mod_eq_of_lt hn
  · intro j hj'
    have hj : j < gs.length := by rwa [ruleOutAll_length] at hj'
    rw [ruleOutAll_getElem gs j hj]
    obtain ⟨hty, hlps, hmem, hcs⟩ := hw j hj
    refine ⟨oeCopy ows (tmA (newT top gs.length) j) j, [], inRO_copy hj, rfl, hty, lpsIn_mono hsub hlps,
      ⟨clear7 (tms.getD j []), [], inRO_tcopy hj, rfl, hmem, lo32_clear7_7 _, inRO_mono hsub hcs,
        ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩⟩,
      inRO_zero, ⟨by simp, fun k hk => absurd hk (Nat.not_lt_zero _)⟩, rfl⟩

/-- **An OUT entry's run is the OUT's words there** (coherent chunks): a 4-word run `e` at entry `j` of the OUT `o`
whose words are `ows`. -/
theorem entry_run {R : RO} {o : BitVec 64} {ows e : List (BitVec 64)} {j : Nat} (hU : ROCoh R) (ho : InRO R o ows)
    (hj : 1 + 4 * j + 4 ≤ ows.length) (he : InRO R (o + BitVec.ofNat 64 (8 + 32 * j)) e) (hel : e.length = 4) :
    e = (ows.drop (1 + 4 * j)).take 4 := by
  have hrun := inRO_run ho (1 + 4 * j) 4 hj
  rw [show o + BitVec.ofNat 64 (8 * (1 + 4 * j)) = o + BitVec.ofNat 64 (8 + 32 * j) by congr 2; omega] at hrun
  exact hU _ _ _ he hrun (by rw [hel]; simp only [List.length_take, List.length_drop]; omega)

/-- The TMAJ address word (`OE_TMAJ`) of an OUT entry's run `e` is `tas[j]` (coherent chunks, `OutRep`'s
placement). -/
theorem entry_tmaj {R : RO} {o : BitVec 64} {gs : List GE} {ows tas e : List (BitVec 64)}
    {tms : List (List (BitVec 64))} {OV : OutV} {j : Nat} (hj : j < gs.length) (hU : ROCoh R) (ho : InRO R o ows)
    (hrep : OutRep OV gs ows tas tms) (he : InRO R (o + BitVec.ofNat 64 (8 + 32 * j)) e) (hel : e.length = 4) :
    oeTmaj e = tas.getD j 0#64 := by
  obtain ⟨hl, -, -, -, hall⟩ := hrep
  obtain ⟨-, h3, -, -, -⟩ := hall j hj
  rw [entry_run hU ho (by omega) he hel]
  show ((ows.drop (1 + 4 * j)).take 4).getD 2 0#64 = _
  rw [getD_take_drop _ _ _ _ (by omega), ← h3]; congr 1; omega

/-- **`OutWords` at coherent chunks**: the words `ows` that `roC` copies (at the OUT `o`) and the TMAJ words `tms`
(at `tas`), with `OutRep`'s placement facts, stand for the entries `OeIn` describes (per entry `j`; `GOut`'s first
conjunct, in either version). -/
theorem outWords_of_coh {R : RO} {o : BitVec 64} {gs : List GE} {ows tas : List (BitVec 64)}
    {tms : List (List (BitVec 64))} {OV : OutV} (hU : ROCoh R)
    (hoe : ∀ j (_ : j < gs.length), OeIn R (o + BitVec.ofNat 64 (8 + 32 * j)) gs[j]) (ho : InRO R o ows)
    (htm : ∀ i (_ : i < tas.length), InRO R (tas.getD i 0#64) (tms.getD i [])) (hrep : OutRep OV gs ows tas tms) :
    OutWords R gs ows tms := by
  have hrep' := hrep
  obtain ⟨hl, -, htl, -, hall⟩ := hrep'
  intro j hj
  obtain ⟨-, -, h8, -, -⟩ := hall j hj
  obtain ⟨e, rw, hine, hel, hty, hlps, htmi, -⟩ := hoe j hj
  have hel4 : e.length = 4 := hel
  have he := entry_run hU ho (by omega) hine hel4
  have e0 : e.getD 0 0#64 = ows.getD (1 + 4 * j) 0#64 := by
    rw [he, getD_take_drop _ _ _ _ (by omega), Nat.add_zero]
  have e1 : e.getD 1 0#64 = ows.getD (2 + 4 * j) 0#64 := by
    rw [he, getD_take_drop _ _ _ _ (by omega)]; congr 1; omega
  have e2 : oeTmaj e = tas.getD j 0#64 := entry_tmaj hj hU ho hrep hine hel4
  obtain ⟨tw, cw, hintw, htwl, hmem, -, hincw, -⟩ := htmi
  have hintw' : InRO R (tas.getD j 0#64) tw := by rw [← e2]; exact hintw
  have htw : tw = tms.getD j [] := hU _ _ _ hintw' (htm j (by omega)) (by rw [htwl, h8]; rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (BitVec.setWidth 32 (ows.getD (1 + 4 * j) 0#64 >>> 32)).toNat = _
    rw [← e0]; exact hty
  · rw [← e1]; exact hlps
  · rw [← htw]; exact hmem
  · rw [← htw]; exact inRO_nil hincw

theorem newOut_recsIn {R Ro : RO} {b : Blk} {p1 o top : BitVec 64} {p : BlockShape} {gs : List GE}
    {ows tas : List (BitVec 64)} {tms : List (List (BitVec 64))} {OV : OutV}
    (hU : ROCoh (Ro ++ R)) (hs : ShapeRd R b p1 p)
    (hoe : ∀ j (_ : j < gs.length), OeIn (Ro ++ R) (o + BitVec.ofNat 64 (8 + 32 * j)) gs[j])
    (ho : InRO (Ro ++ R) o ows) (htm : ∀ i (_ : i < tas.length), InRO (Ro ++ R) (tas.getD i 0#64) (tms.getD i []))
    (hrep : OutRep OV gs ows tas tms) (hn : gs.length < 2 ^ 64) :
    RecsIn (newRx top gs.length ows tms Ro ++ R) p1 top p.recs (ruleOutAll gs) :=
  newOut_recsIn_of hs (outWords_of_coh hU hoe ho htm hrep) hn

/-! ## 2b. The new TMAJs at the K fire: `TmFire` of the cleared majors -/

/-- A TMAJ's words with the count cleared stand for the major without constructors. -/
theorem tmOK_clear {M : TargetMajor} {tm : List (BitVec 64)} (h : TmOK M tm) :
    TmOK { M with ctors := [] } (clear7 tm) :=
  { len := rfl, ind := h.ind, lvls := h.lvls, npc := h.npc, nidx := h.nidx, member := h.member,
    npfvs := h.npfvs, nctors := lo32_clear7_7 tm,
    nnfs := by show (hi32 (clear7 tm) 7).toNat = _; rw [hi32_clear7_7]; exact h.nnfs,
    nds := h.nds }

def TmFire (R : RO) (R32 : Dgen.RO32) (m : BitVec 64) (M : TargetMajor) : Prop :=
  ∃ tm, InRO R m tm ∧ TmOK M tm ∧ Dgen.U32In R32 (tmDs tm) M.ds

/-- **`TmFire` at the copy**: the old TMAJ `M` at `a` (words `w`, coherent chunks `R`), its copy `clear7 w` a run
of the larger chunks `R'` at `a'`, stands there for `M` without constructors. -/
theorem tmFire_clear {R R' : RO} {R32 : Dgen.RO32} (hs : ∀ c ∈ R, c ∈ R') {a a' : BitVec 64} {M : TargetMajor}
    {w : List (BitVec 64)} (hU : ROCoh R) (hf : TmFire R R32 a M) (hw : InRO R a w) (h8 : w.length = 8)
    (hc : InRO R' a' (clear7 w)) : TmFire R' R32 a' { M with ctors := [] } := by
  obtain ⟨tm, hin, hok, hds⟩ := hf
  have e : tm = w := hU _ _ _ hin hw (by rw [hok.len, h8]; rfl)
  subst e
  exact ⟨clear7 tm, hc, tmOK_clear hok, hds⟩

/-- **The new TMAJ `j` is a `TmFire` of `(ruleOutAll gs)[j]`'s major** (what `hFR` reads at the rule-less block),
from the old TMAJ `j` (address `tas[j]`, words `tms[j]`, 8 of them) as a `TmFire` of `gs[j]`'s major, in coherent
chunks. -/
theorem newOut_fire {R Ro : RO} {R32 : Dgen.RO32} {top : BitVec 64} {gs : List GE} {ows tas : List (BitVec 64)}
    {tms : List (List (BitVec 64))} (hU : ROCoh (Ro ++ R)) {j : Nat} (hj : j < gs.length)
    (hw : InRO (Ro ++ R) (tas.getD j 0#64) (tms.getD j [])) (h8 : (tms.getD j []).length = 8)
    (hf : TmFire (Ro ++ R) R32 (tas.getD j 0#64) gs[j].2.1) :
    TmFire (newRx top gs.length ows tms Ro ++ R) R32 (tmA (newT top gs.length) j)
      ((ruleOutAll gs)[j]'(by rw [ruleOutAll_length]; exact hj)).2.1 := by
  rw [ruleOutAll_getElem gs j hj]
  exact tmFire_clear sub_newRx hU hf hw h8 (inRO_tcopy hj)

/-! ## 3. The new chunks are readable -/

/-- **`ROAcc` of the new chunks**, from `ROAcc Ro` and the room's access at `top` (`roC`'s `acc`) for the
`96 n + 8` bytes. -/
theorem newOut_acc [XHost] {S top lim : BitVec 64} {n : Nat} {ows : List (BitVec 64)}
    {tms : List (List (BitVec 64))} {Ro : RO} (hRo : ROAcc Ro) (hA : IbRoomAcc S top lim)
    (hnb : 96 * n + 8 ≤ lim.toNat - top.toNat) : ROAcc (newRx top n ows tms Ro) := by
  have hw := hA.2.2.2
  simp only [newRx, ROAcc, List.length_cons, doneE_length, doneT_length, List.length_nil, Nat.mul_zero]
  refine ⟨?_, ?_, RdOK.zero _, hRo⟩
  · have h := hw.sub 0 (8 * (4 * n + 1)) (by omega)
    simp only [BitVec.add_zero] at h
    exact RdOK.of_wr h
  · exact RdOK.of_wr (hw.sub (8 + 32 * n) (8 * (8 * n)) (by omega))

/-! ## 4. The room's bytes since the entry -/

/-- A word list owns its bytes. -/
theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) (h : 8 * ws.length ≤ 2 ^ 64) :
    (a ↦₆₄* ws) ⊢ memRegion a (8 * ws.length) := by
  induction ws generalizing a with
  | nil =>
    rw [pointsToWords64_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact SepProp.entails_refl _
  | cons w ws ih =>
    have hl : 8 * (w :: ws).length = 8 + 8 * ws.length := by simp only [List.length_cons]; omega
    have h' : 8 * ws.length ≤ 2 ^ 64 := by rw [hl] at h; omega
    rw [pointsToWords64_cons, hl, memRegion_split a 8 _ (by omega)]
    exact sepConj_mono (pointsTo64_memRegion _ _) (ih _ h')

/-- The new OUT and its TMAJs own the `96 n + 8` bytes at `top`. -/
theorem newCells_region (top : BitVec 64) (n : Nat) (ows : List (BitVec 64)) (tms : List (List (BitVec 64)))
    (hn : 96 * n + 8 ≤ 2 ^ 64) :
    ((top ↦₆₄* (BitVec.ofNat 64 n :: doneE ows (newT top n) n)) ∗ (newT top n ↦₆₄* doneT tms n)) ⊢
      memRegion top (96 * n + 8) := by
  rw [show 96 * n + 8 = (8 + 32 * n) + 64 * n by omega, memRegion_split top (8 + 32 * n) (64 * n) (by omega)]
  refine sepConj_mono ?_ ?_
  · have h := words_region top (BitVec.ofNat 64 n :: doneE ows (newT top n) n)
      (by simp only [List.length_cons, doneE_length]; omega)
    rwa [List.length_cons, doneE_length, show 8 * (4 * n + 1) = 8 + 32 * n by omega] at h
  · have h := words_region (newT top n) (doneT tms n) (by rw [doneT_length]; omega)
    rwa [doneT_length, show 8 * (8 * n) = 64 * n by omega] at h

theorem ownCells_newRx (top : BitVec 64) (n : Nat) (ows : List (BitVec 64)) (tms : List (List (BitVec 64)))
    (Ro : RO) :
    Dgen.ownCells (newRx top n ows tms Ro) =
      ((top ↦₆₄* (BitVec.ofNat 64 n :: doneE ows (newT top n) n)) ∗ ((newT top n ↦₆₄* doneT tms n) ∗
        Dgen.ownCells Ro)) := by
  simp only [newRx, Dgen.ownCells, pointsToWords64_nil, emp_sepConj]

theorem room_join {Ro : RO} {J : SepProp} {rt0 top : BitVec 64} {n : Nat} {ows : List (BitVec 64)}
    {tms : List (List (BitVec 64))}
    (h : (Dgen.ownCells Ro ∗ J) ⊢ memRegion rt0 (top.toNat - rt0.toNat)) (hle : rt0.toNat ≤ top.toNat)
    (hn : top.toNat + (96 * n + 8) < 2 ^ 64) :
    (Dgen.ownCells (newRx top n ows tms Ro) ∗ J) ⊢
      memRegion rt0 ((top + BitVec.ofNat 64 (96 * n + 8)).toNat - rt0.toNat) := by
  have ht : (top + BitVec.ofNat 64 (96 * n + 8)).toNat = top.toNat + (96 * n + 8) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 96 * n + 8 < 2 ^ 64)]
    exact Nat.mod_eq_of_lt hn
  rw [← junk_join hle (by rw [ht]; omega : top.toNat ≤ (top + BitVec.ofNat 64 (96 * n + 8)).toNat), ht,
    show top.toNat + (96 * n + 8) - top.toNat = 96 * n + 8 by omega, ownCells_newRx]
  have hc := newCells_region top n ows tms (by omega)
  generalize (top ↦₆₄* (BitVec.ofNat 64 n :: doneE ows (newT top n) n)) = A at hc ⊢
  generalize (newT top n ↦₆₄* doneT tms n) = B at hc ⊢
  generalize Dgen.ownCells Ro = O at h ⊢
  rw [sepConj_assoc, sepConj_assoc, ← sepConj_assoc A B, sepConj_comm (A ∗ B)]
  exact sepConj_mono h hc

section Own

open ROCohProof

theorem cellAt_rw8 (a : BitVec 64) (b : BitVec 8) : CellAt (a ↦₈ b) a (.rw b) := by
  intro h hh
  have : h = Heap.singleton a b := hh
  subst this
  simp [Heap.singleton]

/-- Byte `k` of an owned word is a read-write cell at `a + k`. -/
theorem cellAt_rw64 (a v : BitVec 64) (k : Nat) (hk : k < 8) :
    CellAt (a ↦₆₄ v) (a + BitVec.ofNat 64 k) (.rw (v.extractLsb' (8 * k) 8)) := by
  unfold pointsTo64
  match k, hk with
  | 0, _ => exact CellAt.left (cellAt_rw8 _ _)
  | 1, _ => exact CellAt.right (CellAt.left (cellAt_rw8 _ _))
  | 2, _ => exact CellAt.right (CellAt.right (CellAt.left (cellAt_rw8 _ _)))
  | 3, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.left (cellAt_rw8 _ _))))
  | 4, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.left (cellAt_rw8 _ _)))))
  | 5, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right
      (CellAt.left (cellAt_rw8 _ _))))))
  | 6, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right
      (CellAt.left (cellAt_rw8 _ _)))))))
  | 7, _ => exact CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right (CellAt.right
      (CellAt.right (cellAt_rw8 _ _)))))))
  | k + 8, h => exact absurd h (by omega)

/-- Byte `k` of word `j` of an owned word list is a read-write cell at `a + 8 j + k`. -/
theorem cellAt_owords (ws : List (BitVec 64)) (a : BitVec 64) (j : Nat) (hj : j < ws.length) (k : Nat)
    (hk : k < 8) :
    CellAt (a ↦₆₄* ws) (a + BitVec.ofNat 64 (8 * j + k)) (.rw (ws[j].extractLsb' (8 * k) 8)) := by
  induction ws generalizing a j with
  | nil => simp at hj
  | cons w ws ih =>
    unfold pointsToWords64
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact CellAt.left (cellAt_rw64 a w k hk)
    | succ j =>
      have e : a + BitVec.ofNat 64 (8 * (j + 1) + k) = (a + 8#64) + BitVec.ofNat 64 (8 * j + k) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        congr 2
        omega
      rw [e]
      exact CellAt.right (ih (a + 8#64) j (by simp at hj; omega))

/-- Every byte of every chunk of `Ro ++ R` is a cell of every heap of `ownCells Ro ∗ ROCells R`, holding the
chunk's byte. -/
theorem cellAt_both {Ro R : RO} {c : BitVec 64 × List (BitVec 64)} (hc : c ∈ Ro ++ R) (j : Nat)
    (hj : j < c.2.length) (k : Nat) (hk : k < 8) :
    ∃ cl : HeapCell, cl.byte = c.2[j].extractLsb' (8 * k) 8 ∧
      CellAt (Dgen.ownCells Ro ∗ ROCells R) (c.1 + BitVec.ofNat 64 (8 * j + k)) cl := by
  rcases List.mem_append.mp hc with hc | hc
  · refine ⟨.rw (c.2[j].extractLsb' (8 * k) 8), rfl, CellAt.left ?_⟩
    induction Ro with
    | nil => cases hc
    | cons d Ro ih =>
      unfold Dgen.ownCells
      rcases List.mem_cons.mp hc with rfl | hc
      · exact CellAt.left (cellAt_owords _ _ j hj k hk)
      · exact CellAt.right (ih (List.mem_append_left _ hc) hc)
  · exact ⟨.ro (c.2[j].extractLsb' (8 * k) 8), rfl, CellAt.right (cellAt_cells hc j hj k hk)⟩

theorem cellAt_both_run {Ro R : RO} {a : BitVec 64} {x : List (BitVec 64)} (hx : InRO (Ro ++ R) a x) (j : Nat)
    (hj : j < x.length) (k : Nat) (hk : k < 8) :
    ∃ cl : HeapCell, cl.byte = x[j].extractLsb' (8 * k) 8 ∧
      CellAt (Dgen.ownCells Ro ∗ ROCells R) (a + BitVec.ofNat 64 (8 * j + k)) cl := by
  obtain ⟨c, hc, o, rfl, hl, hr⟩ := hx
  have hxj : x[j] = c.2[o + j]'(by omega) := by
    rw [List.getElem_of_eq hr hj]
    simp only [List.getElem_take, List.getElem_drop]
  have e : c.1 + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * j + k) =
      c.1 + BitVec.ofNat 64 (8 * (o + j) + k) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
    omega
  rw [e, hxj]
  exact cellAt_both hc (o + j) (by omega) k hk

/-- **A heap of `ownCells Ro ∗ ROCells R` makes the chunks `Ro ++ R` coherent.** -/
theorem rocoh_of_own_holds {Ro R : RO} {h : Heap} (hh : (Dgen.ownCells Ro ∗ ROCells R).holds h) :
    ROCoh (Ro ++ R) := by
  intro a x y hx hy hl
  apply List.ext_getElem hl
  intro j hjx hjy
  apply word_of_bytes
  intro k hk
  obtain ⟨c1, hb1, h1⟩ := cellAt_both_run hx j hjx k hk
  obtain ⟨c2, hb2, h2⟩ := cellAt_both_run hy j hjy k hk
  have e := (h1 h hh).symm.trans (h2 h hh)
  rw [← hb1, ← hb2, Option.some.inj e]

/-- **Memory that holds `P`, `P ⊢ (ownCells Ro ∗ ROCells R) ∗ F`, makes `Ro ++ R` coherent** (the form a `wpS`
proof has: its memory fact and an entailment that gathers the chunks). -/
theorem rocoh_of_own {Ro R : RO} {P F : SepProp} {m : Mem 64} (hm : m ⊨ P)
    (he : P ⊢ (Dgen.ownCells Ro ∗ ROCells R) ∗ F) : ROCoh (Ro ++ R) := by
  obtain ⟨h, hh, -⟩ := SepProp.Satisfies.mono he hm
  obtain ⟨h₁, -, -, -, h1, -⟩ := hh
  exact rocoh_of_own_holds h1

end Own

end ConLecheX86.F2.Prove.F11.Drv.CheckBlockTail.R2O
