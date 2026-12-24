import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.Prove.F5c.Contracts
import ConLecheX86.Hand.Kept.FrLx
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.F2.Prove.F7
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7

namespace LxK

variable [XHost] (W : KView)

/-- The registers of `inst_lparams_x`: those of `inst_lparams` (`ILA.regsE`), and the values' list `vsL` is the
payload of the level-list node `us` of the store, from arena unit `us + 4`. -/
def regsX (σ : RState) (a : ConLecheX86.Prove.F7.ILA) (t : MachineData) : Prop :=
  ConLecheX86.Prove.F7.ILA.regsE σ a t ∧ ∃ us : Nat, a.vs = .arena (us + 4) ∧ σ.store.viewLs? us = some a.vsL ∧ us < 2 ^ 32

/-- The signature of `inst_lparams_x` (need `nd`): `inst_lparams`'s with the registers' clause `regsX`. -/
def sigX (nd : Nat) : ConLecheX86.Prove.F7.KSig ConLecheX86.Prove.F7.ILA Nat :=
  { regs := regsX, res := ConLecheX86.Prove.F7.resH, xcells := ConLecheX86.Prove.F7.ILA.xcells, xacc := ConLecheX86.Prove.F7.ILA.xacc, need := nd }

/-- The caller's facts about the image: those of `inst_lparams` (`ILA.xi`), and with the overlay empty and pairs
to read, the names are the `lps` list at u32 cell `q ≥ 1` of ENV's words, the list below ENV's top, its count at
cell `q - 1`; the levels' node `us ≠ 0`; fewer than `2^32` pairs. -/
def xiX (a : ConLecheX86.Prove.F7.ILA) (xi : KImg (KView.withEnv W)) : Prop :=
  ConLecheX86.F2.Prove.F7.ILA.xi W a xi ∧
    (xi.env.n = 0 → a.n = 0 ∨
      ∃ q us : Nat, a.ks = .env xi.env.eb q ∧ a.vs = .arena (us + 4) ∧ 1 ≤ q ∧ us ≠ 0 ∧
        q + a.ksL.length ≤ 2 * xi.env.et ∧
        ConLecheX86.Prove.F5c.u32Of (xi.env.ews.take xi.env.et) (q - 1) = a.ksL.length ∧ a.n < 2 ^ 32)

/-- **The name in `r11`**: with the overlay empty and pairs to read, an installed constant's whose level names begin with the call's. -/
def NameX (a : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.ILA) (t : MachineData) : Prop :=
  a.x.env.n = 0 → a.a.n = 0 ∨ (t.regs.r11.toBitVec ≠ 0#64 ∧
    ∃ L, ConLecheX86.Hand.Kept.FrLx.nmOf a.fe.base a.σ.store t.regs.r11.toBitVec.toNat = some L ∧ a.a.n ≤ L.length ∧ L.take a.a.n = a.a.ksL.take a.a.n)

/-- **`inst_lparams_x` in the knot form** (`fuelTop`; need `nd`): `Red.instLPHF2 ksL vsL e`, as `instLPK`, at the
registers' clause `regsX`, the caller's facts `xiX` and the name's clause `NameX`. -/
def instLPXK (nd : Nat) : Contract (KArgs (KView.withEnv W) ConLecheX86.Prove.F7.ILA) :=
  { rmCX (KView.withEnv W) (sigX nd) (xiX W) (fun x _ _ => Red.instLPHF2 x.ksL x.vsL x.h) fuelTop with
    args := fun a t => (rmCX (KView.withEnv W) (sigX nd) (xiX W) (fun x _ _ => Red.instLPHF2 x.ksL x.vsL x.h) fuelTop).args a t ∧ NameX W a t }

theorem wpS_callLPX {aw : Width} {tgt : RelRegOrMem} {rest : Program} {Q : MachineData → Prop}
    {E : Int64 → MachineData → Prop} {s : MachineData} {P F : SepProp} {f : Int64}
    {nd : Nat}
    (htgt : ∀ mm, SepProp.Satisfies P mm → ∀ pr, @TargetIs _ (.mk aw) tgt { s with dmem := mm } pr f.toBitVec)
    (hc : (instLPXK W nd).Meets 0 f) (y : KArgs (KView.withEnv W) ConLecheX86.Prove.F7.ILA)
    (hmem : P ⊢ KAt (KView.withEnv W) y y.x y.φ ((sigX nd).xcells y.a) s.regs.rsp.toBitVec F)
    (h14 : s.regs.r14.toBitVec = y.S) (h15 : s.regs.r15.toBitVec = y.B)
    (hregs : (sigX nd).regs y.σ y.a (callEntry s 0).noMem) (hxi : xiX W y.a y.x) (hnm : NameX W y (callEntry s 0).noMem)
    (hrep : KRep (KView.withEnv W) y.fe y.x y.σ) (hn : y.φ ≤ ConLecheX86.Prove.F7.fuelTop) (htop : y.φ ≤ ConLecheX86.Prove.F7.fuelTop)
    (hlo : y.lo.toNat + ConLecheX86.Prove.F7.cStackSlack ≤ y.lim.toNat)
    (hneed : y.lo.toNat + (sigX nd).need + 8 ≤ s.regs.rsp.toBitVec.toNat)
    (hacc : KAcc (KView.withEnv W) y.S y.B y.x) (hxacc : (sigX nd).xacc y.a) (harea : StackArea y.lo (s.regs.rsp.toBitVec - 8#64))
    (hal : s.regs.rsp.toBitVec.toNat % 16 = 0) (hdf : s.df = false)
    (hret : ∀ (s' : MachineData) (v : Nat) (σ' : RState) (x' : KImg (KView.withEnv W)) (φ' : Nat),
      Red.instLPHF2 y.a.ksL y.a.vsL y.a.h y.σ = .ok (v, σ') → (sigX nd).res v σ' (afterCall s s').noMem → KRep (KView.withEnv W) y.fe x' σ' →
      KGeom (KView.withEnv W) y.x x' → y.σ.store.Ext σ'.store → φ' ≤ y.φ → ConLecheX86.F2.Prove.F7.KPadsKept y.σ.store σ'.store y.x.img x'.img →
      wpS rest Q E (afterCall s s')
        (SepProp.Satisfies (KAt (KView.withEnv W) y x' φ' ((sigX nd).xcells y.a) s.regs.rsp.toBitVec F)))
    (hend : ∀ (ra a' : Int64) (s' : MachineData),
      ConLecheX86.Prove.Exit.GiveUpAt (callEntry s ra).noMem a' s'.noMem →
      (s'.dmem ⊨ SepProp.anyHeap ∗ F) → E a' s') :
    wpS (.instr (.regular aw .W64 (.call tgt)) :: rest) Q E s (SepProp.Satisfies P) := by
  have hsp := ConLecheX86.Prove.F7.callEntry_rsp s 0
  have hrl := s.regs.rsp.toBitVec.isLt
  have hsub : (s.regs.rsp.toBitVec - 8#64).toNat = s.regs.rsp.toBitVec.toNat - 8 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsplit : memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) =
      memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat) := by
    rw [memRegion_split_below (n := 8) (by omega), hsub]
  refine wpS_callR' htgt hc (x := y) (F := F) (D := 8) (by omega) (by decide) ?_ hal hdf ?_ ?_ ?_ ?_ ?_
  ·
    refine SepProp.entails_trans hmem ?_
    show _ ⊢ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 8) 8 ∗
      ((KCells (KView.withEnv W) y.S y.B y.x ∗ ConLecheX86.Prove.F7.KnotWords y.S y.lim y.φ y.e ∗ (sigX nd).xcells y.a ∗
        memRegion y.lo ((s.regs.rsp.toBitVec - 8#64).toNat - y.lo.toNat)) ∗ F)
    simp only [KAt]
    rw [hsplit]
    xent
  ·
    refine ⟨⟨⟨?_, ?_, hregs, hrep, hn, htop, hlo, ?_⟩, hxi⟩, hnm⟩
    · rw [ConLecheX86.Prove.F7.callEntry_r14]; exact h14
    · rw [ConLecheX86.Prove.F7.callEntry_r15]; exact h15
    · rw [hsp, hsub]; omega
  ·
    intro s' _
    intro mm hmm
    obtain ⟨hh, hh1, hh2⟩ := hmm
    simp only [instLPXK, rmCX, rmC, sepExists_sepConj_left, sepExists_sepConj_right] at hh1
    obtain ⟨v, σ', x', φ', hh1⟩ := hh1
    dsimp only at hh1
    rw [sepConj_assoc (⌜_⌝), sepConj_pure_left_comm, pure_sepConj] at hh1
    obtain ⟨⟨hm, hres, hrep', hgeom, hext, hφ, hext_pk⟩, hh1⟩ := hh1
    refine hret s' v σ' x' φ' hm hres hrep' hgeom hext hφ hext_pk mm ⟨hh, ?_, hh2⟩
    have e : (callEntry s 0).regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 := hsp
    rw [e] at hh1
    refine (show _ ⊢ _ from ?_) hh hh1
    simp only [KAt, Reg64s.get64]
    rw [hsplit]
    xent
  ·
    intro ra a' s' hg hm'
    exact hend ra a' s' hg hm'
  ·
    refine ⟨hacc, hxacc, ?_⟩
    rw [hsp]; exact harea
  ·
    show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact StackArea.guard (slack := 0) harea (by have := harea.1; omega)

end LxK

end ConLecheX86.F2.Prove.F7
