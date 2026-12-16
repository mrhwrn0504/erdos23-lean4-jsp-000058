module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2592 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7059,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  demands := [(0, 4), (1, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2592_valid : lpqSparseCertificateCheck lpqOrder10Cert2592 = true := by
  decide +kernel

def lpqOrder10Cert2593 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7060,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2593_valid : lpqSparseCertificateCheck lpqOrder10Cert2593 = true := by
  decide +kernel

def lpqOrder10Cert2594 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7061,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2594_valid : lpqSparseCertificateCheck lpqOrder10Cert2594 = true := by
  decide +kernel

def lpqOrder10Cert2595 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7062,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2595_valid : lpqSparseCertificateCheck lpqOrder10Cert2595 = true := by
  decide +kernel

def lpqOrder10Cert2596 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7063,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2596_valid : lpqSparseCertificateCheck lpqOrder10Cert2596 = true := by
  decide +kernel

def lpqOrder10Cert2597 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7064,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2597_valid : lpqSparseCertificateCheck lpqOrder10Cert2597 = true := by
  decide +kernel

def lpqOrder10Cert2598 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7065,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2598_valid : lpqSparseCertificateCheck lpqOrder10Cert2598 = true := by
  decide +kernel

def lpqOrder10Cert2599 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7076,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2599_valid : lpqSparseCertificateCheck lpqOrder10Cert2599 = true := by
  decide +kernel

def lpqOrder10Cert2600 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7077,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2600_valid : lpqSparseCertificateCheck lpqOrder10Cert2600 = true := by
  decide +kernel

def lpqOrder10Cert2601 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7082,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2601_valid : lpqSparseCertificateCheck lpqOrder10Cert2601 = true := by
  decide +kernel

def lpqOrder10Cert2602 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7084,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2602_valid : lpqSparseCertificateCheck lpqOrder10Cert2602 = true := by
  decide +kernel

def lpqOrder10Cert2603 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7085,
  edges := [(0, 5), (0, 6), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2603_valid : lpqSparseCertificateCheck lpqOrder10Cert2603 = true := by
  decide +kernel

def lpqOrder10Cert2604 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7086,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2604_valid : lpqSparseCertificateCheck lpqOrder10Cert2604 = true := by
  decide +kernel

def lpqOrder10Cert2605 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7089,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2605_valid : lpqSparseCertificateCheck lpqOrder10Cert2605 = true := by
  decide +kernel

def lpqOrder10Cert2606 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7091,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2606_valid : lpqSparseCertificateCheck lpqOrder10Cert2606 = true := by
  decide +kernel

def lpqOrder10Cert2607 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7096,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  demands := [(0, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2607_valid : lpqSparseCertificateCheck lpqOrder10Cert2607 = true := by
  decide +kernel

def lpqOrder10Cert2608 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7097,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2608_valid : lpqSparseCertificateCheck lpqOrder10Cert2608 = true := by
  decide +kernel

def lpqOrder10Cert2609 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7098,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2609_valid : lpqSparseCertificateCheck lpqOrder10Cert2609 = true := by
  decide +kernel

def lpqOrder10Cert2610 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7099,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2610_valid : lpqSparseCertificateCheck lpqOrder10Cert2610 = true := by
  decide +kernel

def lpqOrder10Cert2611 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7106,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2611_valid : lpqSparseCertificateCheck lpqOrder10Cert2611 = true := by
  decide +kernel

def lpqOrder10Cert2612 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7128,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2612_valid : lpqSparseCertificateCheck lpqOrder10Cert2612 = true := by
  decide +kernel

def lpqOrder10Cert2613 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7131,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2613_valid : lpqSparseCertificateCheck lpqOrder10Cert2613 = true := by
  decide +kernel

def lpqOrder10Cert2614 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7134,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2614_valid : lpqSparseCertificateCheck lpqOrder10Cert2614 = true := by
  decide +kernel

def lpqOrder10Cert2615 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7135,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2615_valid : lpqSparseCertificateCheck lpqOrder10Cert2615 = true := by
  decide +kernel

end Erdos23
