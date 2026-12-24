import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRO
import ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCodeText

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F11
open ConLecheX86.Prove.F7 hiding KAcc KArgs KAt KCells KGeom KImg KRep KView rmC
open ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Leaf
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.F9 (pointsToWords32RO words32RO_splitB)
open ConLecheX86.F2.Prove.F11.Leaf.CloseTele (bytesW_W32_surj memRegion_four pts32_region region_words32 words32_region cOf cOf_ge cOf_le cOf_mod carve uncarve wpS_carve wpS_ent area_split40 frame5 ret_mem FrameCells end_any u32s_getD zx32 take_set_succ FrameS frame_rel ret_mem_b zext32 uncarve_at piAll piAll_nil piAll_cons piAll_snoc go_cons go_nil_bind go_cons_bind close_eq piAll_take_succ)
open ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRK (closeTeleRK wpS_hsRO hsRO_eq getD_of_map)

namespace ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRO

open_if_ns ConLecheX86.Prove
open ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode (code)

/-- **`ib_close_tele` meets its contract.** The code the reader reads from the pinned text of `ib_close_tele`, placed anywhere in any host program, meets `closeTeleRK T nd` for every own need `nd ≥ 40`, whenever the code at
`abs_range` and `st_mk_pi` meets theirs at a need `c` with `c + 64 ≤ cStackSlack`: the call returns `rax` = the
value of `closeTelescope ds i body` with the new state's image in memory, or ends at a give-up (a callee's, or
`cl_exhausted` when the buffer of `n + 1` u32 below the frame would go below the limit word). -/
theorem ib_close_tele_meetsRK [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k)
    (c nd : Nat) (hnd : 40 ≤ nd) (hc : c + 64 ≤ cStackSlack)
    (har : (absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hpi : (mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (closeTeleRK T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele") := by
  rw [← ConLecheX86.F2.Prove.F11.Leaf.CloseTeleCode.code_eq_text] at hk
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts T nd x R ra t).runs_label (fun
      | .entry => r_entry T hk nd hnd x R ra t
      | .room => r_room T hk nd x R ra t
      | .dom j σc xc φc pre ws => r_dom T hk nd (by omega) har x R ra t j σc xc φc pre ws
      | .pis j σc xc φc ds' inner ws => r_pis T hk nd (by omega) hpi x R ra t j σc xc φc ds' inner ws) .entry rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, StackOK.ret hstk (by decide)⟩
    hmem

theorem ib_close_tele_meetsIC [XHost] (T : TierI) {k : Nat}
    (hk : XInfixAt ConLecheX86.Text.F2.fn.ib_close_tele k)
    (c nd : Nat) (hnd : 40 ≤ nd) (hc : c + 64 ≤ cStackSlack)
    (har : (absRangeK T c).Meets 0 (Kraken.Labels.label! "abs_range"))
    (hpi : (mkPiK T c).Meets 0 (Kraken.Labels.label! "st_mk_pi")) :
    (ConLecheX86.F2.Prove.F11.G4.closeTeleIC T nd).Meets 0 (Kraken.Labels.label! "ib_close_tele") :=
  ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRK.closeTeleIC_of_RK T (ib_close_tele_meetsRK T hk c nd hnd hc har hpi)

end ConLecheX86.F2.Prove.F11.Leaf.CloseTeleRO
