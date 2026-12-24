import ConLecheX86.Hand.Prove.F7.DomMatch.Meets
import ConLecheX86.Hand.Prove.F7.DomMatch.Go0Meets

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.DomMatch

open ConLecheX86.F2.Prove.F7 (KView KArgs KCells KRep KGeom rmC DMA resHit domMatchGoK)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC go0C goModel Fits)

variable [XHost]

/-- **The knot form of `dom_match_go0`**: that of `dom_match_go`, for a term `e` that fits the range: every entry is cut at 0, and `e` names no variable beyond the entries. -/
def domMatchGo0FK (V : KView) (nd : Nat) : Contract (KArgs V DMA) :=
  { domMatchGoK V nd with args := fun a t => (domMatchGoK V nd).args a t ∧ Fits (gOf a) a.a.e 0 }

/-- **`dom_match_go0` meets the knot form** wherever it meets `go0C`, for every stack need `nd`. -/
theorem domMatchGo0FK_of_go0C {V : KView} {nd : Nat}
    (hc : go0C.Meets 0 (Kraken.Labels.label! "dom_match_go0")) :
    (domMatchGo0FK V nd).Meets 0 (Kraken.Labels.label! "dom_match_go0") := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨⟨h14, h15, ⟨hdi, hsi, hdx, h10, h11, hk1, htop, hde, hdt, hcs⟩, hrep, _, _, hslack, _⟩, hft⟩ := hargs
  replace hcall : Kraken.X64.SysV.Call 0 (SepProp.Satisfies ((domMatchGoK V nd).pre a t.noMem ∗ R)) ra t := hcall
  obtain ⟨hka, hxacc, harea⟩ := hacc
  have hsplit := pre_split V nd a t.noMem R h14 h15
  rw [hsplit] at hcall
  have hargs' : go0C.args (gOf a) t.noMem := by
    refine ⟨⟨hrep.1, ?_, h10, h11, htop, ?_, ?_, ?_, hcs⟩, ?_, ?_⟩
    · simp only [ConLecheX86.Prove.F7.cStackSlack] at hslack; simp only [gOf]; omega
    · show (a.σ.store.decodeE t.regs.rdi.toBitVec.toNat).isSome
      rw [show t.regs.rdi.toBitVec.toNat = a.a.e from hdi]; exact hde
    · show (a.σ.store.decodeE t.regs.rsi.toBitVec.toNat).isSome
      rw [show t.regs.rsi.toBitVec.toNat = a.a.t from hsi]; exact hdt
    · show t.regs.rdx.toBitVec.toNat < satLbr
      rw [show t.regs.rdx.toBitVec.toNat = 0 from hdx]; decide
    · show t.regs.rdx.toBitVec.toNat = 0
      exact hdx
    · show Fits (gOf a) t.regs.rdi.toBitVec.toNat 0
      rw [show t.regs.rdi.toBitVec.toNat = a.a.e from hdi]; exact hft
  have hacc' : go0C.acc (gOf a) t.noMem := by
    refine ⟨?_, ?_, hxacc, harea⟩
    · show RdOK t.regs.r15.toBitVec (4 * a.x.img.us.length)
      rw [show t.regs.r15.toBitVec = a.B from h15]; exact hka.1.2.1
    · show RdOK (t.regs.r14.toBitVec + 56#64) 8
      rw [show t.regs.r14.toBitVec = a.S from h14]; exact RdOK.of_wr (hka.1.1.sub 56 8 (by omega))
  refine eventually_weaken _ _ _ _ ?_ (hc (gOf a) (restD V a ∗ R) ra t hcall hargs' hacc' hstk)
  intro st hout
  rcases hout with ⟨hpc, hret, hkept, hres⟩ | ⟨hend, hmem⟩
  · left
    have hb : resHit (domMatchCall a.σ.store a.a.e a.a.args a.a.t) a.σ st.data.noMem := by
      obtain ⟨hr, -, -⟩ := hres
      refine hit_of_bool hr ?_
      intro hb
      have e1 : t.regs.rdi.toBitVec.toNat = a.a.e := hdi
      have e2 : t.regs.rsi.toBitVec.toNat = a.a.t := hsi
      have e3 : t.regs.rdx.toBitVec.toNat = 0 := hdx
      have hsz : a.a.args.size = a.a.cs.length := by
        simp only [DMA.args, List.size_toArray, List.length_map]
      have hk0 : a.a.cs.length ≠ 0 := by omega
      simp only [goModel, gOf, MachineData.noMem, e1, e2, e3] at hb
      simp only [domMatchCall, hsz, hk0, ite_false]
      exact hb
    obtain ⟨h1, h2, h3, hm⟩ := hret
    refine ⟨hpc, ⟨h1, h2, h3, ?_⟩, hkept, trivial⟩
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m hm' => Std.ExtHashMap.sep_mono (fun _ h => h)
      (fun m2 hm2 => ?_) hm') hm
    have hm3 : m2 ⊨ (domMatchGoK V nd).pre a t.noMem ∗ R := by
      rw [hsplit]; exact hm2
    exact SepProp.Satisfies.mono (sepConj_mono_left (pre_post V nd a t.noMem st.data.noMem hb hrep)) hm3
  · right
    refine ⟨hend, ?_⟩
    refine SepProp.Satisfies.mono ?_ hmem
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

end ConLecheX86.Hand.Prove.F7.DomMatch
