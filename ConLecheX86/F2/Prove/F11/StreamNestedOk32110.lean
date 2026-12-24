import ConLecheX86Text.Version37
import ConLecheX86.F2.Prove.F11.G4.RecsIC32283
import ConLecheX86.F2.Prove.F11.StreamNestedBv
import ConLecheX86.F2.Prove.F11.StreamNested3292
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.Blk.CtorGroupsC
import ConLecheX86.F2.Prove.F11.Blk.MemberCountsC
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G0.Contracts2
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamNestedCmp
import ConLecheX86.F2.Prove.F11.StreamNestedCmpLoop
import ConLecheX86.F2.Prove.F11.StreamNestedDefs
import ConLecheX86.F2.Prove.F11.StreamNestedLem
import ConLecheX86.F2.Prove.F11.StreamNestedLev
import ConLecheX86.F2.Prove.F11.StreamNestedModel
import ConLecheX86.F2.Prove.F11.StreamNestedOkCode
import ConLecheX86.F2.Prove.F11.StreamNestedPin
import ConLecheX86.F2.Prove.F11.StreamNestedRel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.IotaB
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KCallX
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.LitK
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.StreamNestedOkCodeText

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

open Kraken.X64.Parser
open X86WP.Loop

namespace ConLecheX86.F2.Prove.F11.StreamNested32
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.StreamNested32

open_if_ns ConLecheX86.Prove.F11.StreamNested
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.StreamNested
open ConLecheX86.F2.Prove.F11.StreamNestedOkCode (code code_eq_text)

set_option linter.unusedSectionVars false

variable (T : TierI) [XHost] (FR32 : Store → RO → Dgen.RO32 → BitVec 64 → TargetMajor → Nat → Prop)

/-- The old predicate at fixed u32 chunks `R32`. -/
abbrev FRo (R32 : Dgen.RO32) : Store → RO → BitVec 64 → TargetMajor → Nat → Prop :=
  fun st R m M rP => FR32 st R R32 m M rP

/-- The old ghost of a ghost at the u32 chunks: the same knot, room and record, `R32` dropped. -/
abbrev drop (y : IArgs T NestedArgs32) : IArgs T NestedArgs :=
  ⟨y.S, y.B, y.fe, y.x, y.σ, y.φ, y.lo, y.lim, y.rb, y.rt, y.rl, y.a.toNestedArgs⟩

/-- The entry: the twin's pre with the frame `R` is the old pre with the frame `R ∗ ROCells32 R32`. -/
theorem pre_eq (nd : Nat) (y : IArgs T NestedArgs32) (t : MachineData) (R : SepProp) :
    (nestedOkIC32 T FR32 nd).pre y t ∗ R ⊢
      (C T (FRo FR32 y.a.R32) nd).pre (drop T y) t ∗ (R ∗ Dgen.ROCells32 y.a.R32) := by
  show (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
      (ROCells y.a.R ∗ Dgen.ROCells32 y.a.R32) ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R ⊢
    (KCells T.V y.S y.B y.x ∗ KnotWords y.S y.lim y.φ false ∗ IbRoom y.S y.rb y.rt y.rl ∗
      ROCells y.a.R ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ (R ∗ Dgen.ROCells32 y.a.R32)
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

/-- The return: the old post with the frame `R ∗ ROCells32 R32` is the twin's post with the frame `R`. -/
theorem post_eq (nd : Nat) (y : IArgs T NestedArgs32) (t s : MachineData) (R : SepProp) :
    (C T (FRo FR32 y.a.R32) nd).post (drop T y) t s ∗ (R ∗ Dgen.ROCells32 y.a.R32) ⊢
      (nestedOkIC32 T FR32 nd).post y t s ∗ R := by
  show (∃∗ v : Bool, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64, _) ∗ _ ⊢
    (∃∗ v : Bool, ∃∗ σ' : RState, ∃∗ x' : KImg T.V, ∃∗ φ' : Nat, ∃∗ rt' : BitVec 64, _) ∗ _
  simp only [sepExists_sepConj_left]
  refine Entails.sepExists_elim fun v => Entails.sepExists_right v ?_
  refine Entails.sepExists_elim fun σ' => Entails.sepExists_right σ' ?_
  refine Entails.sepExists_elim fun x' => Entails.sepExists_right x' ?_
  refine Entails.sepExists_elim fun φ' => Entails.sepExists_right φ' ?_
  refine Entails.sepExists_elim fun rt' => Entails.sepExists_right rt' ?_
  exact X86WP.Heap.Entails.of_eq (by ac_rfl)

/-- The region of the entry cut at the u32 chunks, at every chunk list whose bytes may be read: the one region
that calls `ib_aux_rule_fire`. -/
abbrev EntryOf (nd : Nat) : Prop :=
  ∀ (R32 : Dgen.RO32), Dgen.ROAcc32 R32 → ∀ (a : IArgs T NestedArgs) (R : SepProp) (ra : Int64)
    (t : MachineData), (cuts T (FRo FR32 R32) nd a (R ∗ Dgen.ROCells32 R32) ra t).Region
      ((C T (FRo FR32 R32) nd).Outcome 0 a (R ∗ Dgen.ROCells32 R32) ra t) .entry

theorem nestedOk32_meets_of {k : Nat} (hk : XInfixAt code k) (nd nm nb : Nat)
    (hLL : (liftLooseK T nm).Meets 0 (Kraken.Labels.label! "lift_ln"))
    (hB : (mkBVarK T nb).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hnm : nm + 8 ≤ 331776) (hnb : nb + 8 ≤ 331776) (h40 : 40 ≤ nd)
    (hentry : EntryOf T FR32 nd) :
    (nestedOkIC32 T FR32 nd).Meets 0 (Kraken.Labels.label! "ib_stream_nested_ok") := by
  intro y R ra t hcall hargs hacc hstk
  have hcall' : Kraken.X64.SysV.Call 0 (SepProp.Satisfies
      ((C T (FRo FR32 y.a.R32) nd).pre (drop T y) t.noMem ∗ (R ∗ Dgen.ROCells32 y.a.R32))) ra t := by
    obtain ⟨hal, hdf, hm⟩ := hcall
    exact ⟨hal, hdf, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono (pre_eq T FR32 nd y t.noMem R) h) h) hm⟩
  have hmem := sysv_call_heap (by lia) hcall'
  obtain ⟨hal, hdf, -⟩ := hcall'
  have hacc' : (C T (FRo FR32 y.a.R32) nd).acc (drop T y) t.noMem :=
    ⟨hacc.1, hacc.2.1, hacc.2.2.1.1, hacc.2.2.2⟩
  have hrun := (cuts T (FRo FR32 y.a.R32) nd (drop T y) (R ∗ Dgen.ROCells32 y.a.R32) ra t).runs_label
    (fun
      | .entry => hentry y.a.R32 hacc.2.2.1.2 (drop T y) R ra t
      | .lev g => r_lev T _ hk nd _ _ ra t g
      | .levok g => r_levok T _ hk nd h40 _ _ ra t g
      | .pin g => r_pin T _ hk nd nm hLL hnm _ _ ra t g
      | .pinsdone g => r_pinsdone T _ hk nd _ _ ra t g
      | .bv g => r_bv T _ hk nd nb hB hnb _ _ ra t g
      | .bvdone g => r_bvdone T _ hk nd _ _ ra t g
      | .cmp g => r_cmp T _ hk nd _ _ ra t g
      | .rel g => r_rel T _ hk nd _ _ ra t g
      | .fls g => r_fls T _ hk nd _ _ ra t g
      | .ret g => r_ret T _ hk nd h40 _ _ ra t g)
    .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc'⟩ hmem
  refine eventually_weaken _ _ _ _ (fun st ho => ?_) hrun
  rcases ho with ⟨hpc, ⟨h1, h2, h3, hm⟩, hk', hr⟩ | ⟨he, hany⟩
  · exact Or.inl ⟨hpc, ⟨h1, h2, h3, Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ h => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun _ h => SepProp.Satisfies.mono (post_eq T FR32 nd y t.noMem st.data.noMem R) h) h) hm⟩, hk', hr⟩
  · refine Or.inr ⟨he, SepProp.Satisfies.mono ?_ hany⟩
    rw [sepConj_comm R (Dgen.ROCells32 y.a.R32), ← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

/-- `fireFR32` makes the class's `ds` live: its last conjunct. -/
theorem fireFR32_live : ∀ st R R32 m M rP, fireFR32 st R R32 m M rP → ∀ d ∈ M.ds, LiveE st d := by
  intro _ _ _ _ _ _ h
  obtain ⟨_, _, _, _, _, hl⟩ := h
  exact hl

theorem ib_stream_nested_ok_meets32 {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_stream_nested_ok k) (nd nf ns nl nm nb : Nat)
    (hF : (auxFireIC32 T FR32 nf).Meets 0 (Kraken.Labels.label! "ib_aux_rule_fire"))
    (hS : (stripPisBodyIC T ns).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hL : (spineLenK T nl).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hLL : (liftLooseK T nm).Meets 0 (Kraken.Labels.label! "lift_ln"))
    (hB : (mkBVarK T nb).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hFR : ∀ st R R32 m M rP, FR32 st R R32 m M rP → ∀ d ∈ M.ds, LiveE st d)
    (hnm : nm + 8 ≤ 331776) (hnb : nb + 8 ≤ 331776)
    (hnd : 64 + nf ≤ nd ∧ 64 + ns ≤ nd ∧ 64 + nl ≤ nd ∧ 64 + nm ≤ nd ∧ 64 + nb ≤ nd) :
    (nestedOkIC32 T FR32 nd).Meets 0 (Kraken.Labels.label! "ib_stream_nested_ok") := by
  obtain ⟨h1, h2, h3, -, -⟩ := hnd
  exact nestedOk32_meets_of T FR32 (code_eq_text ▸ hk) nd nm nb hLL hB hnm hnb (by lia)
    (fun R32 hro32 a R ra t => r_entry32 (T := T) (FR32 := FR32) (code_eq_text ▸ hk) nd nf ns nl hF hS hL hFR
      ⟨by lia, by lia, by lia⟩ R32 hro32 a R ra t)

/-- The same at the generator's predicate `fireFR32` (the row's form). -/
theorem ib_stream_nested_ok_meets_fireFR32 {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.Version37.fn.ib_stream_nested_ok k) (nd nf ns nl nm nb : Nat)
    (hF : (auxFireIC32 T fireFR32 nf).Meets 0 (Kraken.Labels.label! "ib_aux_rule_fire"))
    (hS : (stripPisBodyIC T ns).Meets 0 (Kraken.Labels.label! "ib_strip_pis_body"))
    (hL : (spineLenK T nl).Meets 0 (Kraken.Labels.label! "spine_len"))
    (hLL : (liftLooseK T nm).Meets 0 (Kraken.Labels.label! "lift_ln"))
    (hB : (mkBVarK T nb).Meets 0 (Kraken.Labels.label! "st_mk_bvar"))
    (hnm : nm + 8 ≤ 331776) (hnb : nb + 8 ≤ 331776)
    (hnd : 64 + nf ≤ nd ∧ 64 + ns ≤ nd ∧ 64 + nl ≤ nd ∧ 64 + nm ≤ nd ∧ 64 + nb ≤ nd) :
    (nestedOkIC32 T fireFR32 nd).Meets 0 (Kraken.Labels.label! "ib_stream_nested_ok") :=
  ib_stream_nested_ok_meets32 T fireFR32 hk nd nf ns nl nm nb hF hS hL hLL hB fireFR32_live hnm hnb hnd

end ConLecheX86.F2.Prove.F11.StreamNested32
