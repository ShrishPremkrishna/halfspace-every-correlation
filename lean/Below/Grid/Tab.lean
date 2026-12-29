import Below.Grid.Tab.R00
import Below.Grid.Tab.R01
import Below.Grid.Tab.R02
import Below.Grid.Tab.R03
import Below.Grid.Tab.R04
import Below.Grid.Tab.R05
import Below.Grid.Tab.R06
import Below.Grid.Tab.R07
import Below.Grid.Tab.R08
import Below.Grid.Tab.R09
import Below.Grid.Tab.R10
import Below.Grid.Tab.R11
import Below.Grid.Tab.R12
import Below.Grid.Tab.R13
import Below.Grid.Tab.R14
import Below.Grid.Tab.R15
import Below.Grid.Tab.R16
import Below.Grid.Tab.R17
import Below.Grid.Tab.R18
import Below.Grid.Tab.R19
import Below.Grid.Tab.R20
import Below.Grid.Tab.R21
import Below.Grid.Tab.R22
import Below.Grid.Tab.R23
import Below.Grid.Tab.R24
import Below.Grid.Tab.R25
import Below.Grid.Tab.R26
import Below.Grid.Tab.R27
import Below.Grid.Tab.R28
import Below.Grid.Tab.R29
import Below.Grid.Tab.R30
import Below.Grid.Tab.R31
import Below.Grid.Tab.R32
import Below.Grid.Tab.R33
import Below.Grid.Tab.R34
import Below.Grid.Tab.R35
import Below.Grid.Tab.R36
import Below.Grid.Tab.R37
import Below.Grid.Tab.R38
import Below.Grid.Tab.R39
import Below.Grid.Tab.R40
import Below.Grid.Tab.R41

/-! # All the rows pass. -/
namespace Every.Band.Grid.K
set_option maxRecDepth 4000 in
theorem rows_pass : ∀ r ∈ rows, r.ok = true :=
  List.forall_mem_cons.2 ⟨r0_ok, List.forall_mem_cons.2 ⟨r1_ok, List.forall_mem_cons.2 ⟨r2_ok, List.forall_mem_cons.2 ⟨r3_ok, List.forall_mem_cons.2 ⟨r4_ok, List.forall_mem_cons.2 ⟨r5_ok, List.forall_mem_cons.2 ⟨r6_ok, List.forall_mem_cons.2 ⟨r7_ok, List.forall_mem_cons.2 ⟨r8_ok, List.forall_mem_cons.2 ⟨r9_ok, List.forall_mem_cons.2 ⟨r10_ok, List.forall_mem_cons.2 ⟨r11_ok, List.forall_mem_cons.2 ⟨r12_ok, List.forall_mem_cons.2 ⟨r13_ok, List.forall_mem_cons.2 ⟨r14_ok, List.forall_mem_cons.2 ⟨r15_ok, List.forall_mem_cons.2 ⟨r16_ok, List.forall_mem_cons.2 ⟨r17_ok, List.forall_mem_cons.2 ⟨r18_ok, List.forall_mem_cons.2 ⟨r19_ok, List.forall_mem_cons.2 ⟨r20_ok, List.forall_mem_cons.2 ⟨r21_ok, List.forall_mem_cons.2 ⟨r22_ok, List.forall_mem_cons.2 ⟨r23_ok, List.forall_mem_cons.2 ⟨r24_ok, List.forall_mem_cons.2 ⟨r25_ok, List.forall_mem_cons.2 ⟨r26_ok, List.forall_mem_cons.2 ⟨r27_ok, List.forall_mem_cons.2 ⟨r28_ok, List.forall_mem_cons.2 ⟨r29_ok, List.forall_mem_cons.2 ⟨r30_ok, List.forall_mem_cons.2 ⟨r31_ok, List.forall_mem_cons.2 ⟨r32_ok, List.forall_mem_cons.2 ⟨r33_ok, List.forall_mem_cons.2 ⟨r34_ok, List.forall_mem_cons.2 ⟨r35_ok, List.forall_mem_cons.2 ⟨r36_ok, List.forall_mem_cons.2 ⟨r37_ok, List.forall_mem_cons.2 ⟨r38_ok, List.forall_mem_cons.2 ⟨r39_ok, List.forall_mem_cons.2 ⟨r40_ok, List.forall_mem_cons.2 ⟨r41_ok, List.forall_mem_cons.2 ⟨r42_ok, List.forall_mem_cons.2 ⟨r43_ok, List.forall_mem_cons.2 ⟨r44_ok, List.forall_mem_cons.2 ⟨r45_ok, List.forall_mem_cons.2 ⟨r46_ok, List.forall_mem_cons.2 ⟨r47_ok, List.forall_mem_cons.2 ⟨r48_ok, List.forall_mem_cons.2 ⟨r49_ok, List.forall_mem_cons.2 ⟨r50_ok, List.forall_mem_cons.2 ⟨r51_ok, List.forall_mem_cons.2 ⟨r52_ok, List.forall_mem_cons.2 ⟨r53_ok, List.forall_mem_cons.2 ⟨r54_ok, List.forall_mem_cons.2 ⟨r55_ok, List.forall_mem_cons.2 ⟨r56_ok, List.forall_mem_cons.2 ⟨r57_ok, List.forall_mem_cons.2 ⟨r58_ok, List.forall_mem_cons.2 ⟨r59_ok, List.forall_mem_cons.2 ⟨r60_ok, List.forall_mem_cons.2 ⟨r61_ok, List.forall_mem_cons.2 ⟨r62_ok, List.forall_mem_cons.2 ⟨r63_ok, List.forall_mem_cons.2 ⟨r64_ok, List.forall_mem_cons.2 ⟨r65_ok, List.forall_mem_cons.2 ⟨r66_ok, List.forall_mem_cons.2 ⟨r67_ok, List.forall_mem_cons.2 ⟨r68_ok, List.forall_mem_cons.2 ⟨r69_ok, List.forall_mem_cons.2 ⟨r70_ok, List.forall_mem_cons.2 ⟨r71_ok, List.forall_mem_cons.2 ⟨r72_ok, List.forall_mem_cons.2 ⟨r73_ok, List.forall_mem_cons.2 ⟨r74_ok, List.forall_mem_cons.2 ⟨r75_ok, List.forall_mem_cons.2 ⟨r76_ok, List.forall_mem_cons.2 ⟨r77_ok, List.forall_mem_cons.2 ⟨r78_ok, List.forall_mem_cons.2 ⟨r79_ok, List.forall_mem_cons.2 ⟨r80_ok, List.forall_mem_cons.2 ⟨r81_ok, List.forall_mem_cons.2 ⟨r82_ok, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Every.Band.Grid.K
