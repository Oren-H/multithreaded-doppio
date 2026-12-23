import ConLecheX86Text.Version14
import ConLecheX86.Hand.Prove.F7.DomMatch.Meets
import ConLecheX86.Hand.Prove.F7.DomMatch.Go0Meets
import ConLecheX86.Hand.Prove.F7.DomMatch.Code0Text

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.Hand.Prove.F7.DomMatch

open ConLecheX86.F2.Prove.F7 (KView KArgs KCells KRep KGeom rmC DMA resHit domMatchGoK)
open ConLecheX86.Hand.Prove.F7.DomMatch.Go (GoA GoCells goC go0C goModel goC_meets_code go0C_meets_code)
open ConLecheX86.Hand.Prove.F7.DomMatch.Code (codeG code_eq_text)
open ConLecheX86.Hand.Prove.F7.DomMatch.Code0 (code0 code0_eq_text)

variable [XHost]

/-- **`dom_match_go0` meets the knot form** wherever it meets `go0C`, for every stack need `nd`. -/
theorem domMatchGoK_of_go0C {V : KView} {nd : Nat}
    (hc : go0C.Meets 0 (Kraken.Labels.label! "dom_match_go0")) :
    (domMatchGoK V nd).Meets 0 (Kraken.Labels.label! "dom_match_go0") := by
  intro a R ra t hcall hargs hacc hstk
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, h10, h11, hk1, htop, hde, hdt, hcs⟩, hrep, _, _, hslack, _⟩ := hargs
  obtain ⟨hka, hxacc, harea⟩ := hacc
  have hsplit := pre_split V nd a t.noMem R h14 h15
  rw [hsplit] at hcall
  have hargs' : go0C.args (gOf a) t.noMem := by
    refine ⟨⟨hrep.1, ?_, h10, h11, htop, ?_, ?_, ?_, hcs⟩, ?_⟩
    · simp only [ConLecheX86.Prove.F7.cStackSlack] at hslack; simp only [gOf]; omega
    · show (a.σ.store.decodeE t.regs.rdi.toBitVec.toNat).isSome
      rw [show t.regs.rdi.toBitVec.toNat = a.a.e from hdi]; exact hde
    · show (a.σ.store.decodeE t.regs.rsi.toBitVec.toNat).isSome
      rw [show t.regs.rsi.toBitVec.toNat = a.a.t from hsi]; exact hdt
    · show t.regs.rdx.toBitVec.toNat < satLbr
      rw [show t.regs.rdx.toBitVec.toNat = 0 from hdx]; decide
    · show t.regs.rdx.toBitVec.toNat = 0
      exact hdx
  have hacc' : go0C.acc (gOf a) t.noMem := by
    refine ⟨?_, ?_, hxacc, harea⟩
    · show RdOK t.regs.r15.toBitVec (4 * a.x.img.us.length)
      rw [show t.regs.r15.toBitVec = a.B from h15]; exact RdOK.of_wr hka.1.2.1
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

/-- **`dom_match_go0` meets `domMatchGoK V nd`** (reservation 0), for every view and every stack need, on every
host that holds the texts of `dom_match.s` and `dom_match_go0.s`. -/
theorem domMatchGo0K_meets {k k0 : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.dom_match k)
    (hk0 : XInfixAt ConLecheX86.Text.Version14.fn.dom_match_go0 k0) (V : KView) {nd : Nat} :
    (domMatchGoK V nd).Meets 0 (Kraken.Labels.label! "dom_match_go0") := by
  have hk' : XInfixAt codeG k := by rw [show codeG = ConLecheX86.Text.Version14.fn.dom_match from code_eq_text]; exact hk
  have hk0' : XInfixAt code0 k0 := by
    rw [show code0 = ConLecheX86.Text.Version14.fn.dom_match_go0 from code0_eq_text]; exact hk0
  exact domMatchGoK_of_go0C (go0C_meets_code hk0' (goC_meets_code hk' (armsOK hk')))

end ConLecheX86.Hand.Prove.F7.DomMatch
