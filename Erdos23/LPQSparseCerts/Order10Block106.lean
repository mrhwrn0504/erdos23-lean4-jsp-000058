module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert2544 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6727,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8)],
  demands := [(0, 1), (0, 4), (1, 3), (3, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2544_valid : lpqSparseCertificateCheck lpqOrder10Cert2544 = true := by
  decide +kernel

def lpqOrder10Cert2545 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6728,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2545_valid : lpqSparseCertificateCheck lpqOrder10Cert2545 = true := by
  decide +kernel

def lpqOrder10Cert2546 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6729,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2546_valid : lpqSparseCertificateCheck lpqOrder10Cert2546 = true := by
  decide +kernel

def lpqOrder10Cert2547 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6730,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  demands := [(0, 2), (0, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(198, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2547_valid : lpqSparseCertificateCheck lpqOrder10Cert2547 = true := by
  decide +kernel

def lpqOrder10Cert2548 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6731,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 3), (1, 3), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(326, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2548_valid : lpqSparseCertificateCheck lpqOrder10Cert2548 = true := by
  decide +kernel

def lpqOrder10Cert2549 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6733,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2549_valid : lpqSparseCertificateCheck lpqOrder10Cert2549 = true := by
  decide +kernel

def lpqOrder10Cert2550 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6734,
  edges := [(0, 5), (0, 6), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2550_valid : lpqSparseCertificateCheck lpqOrder10Cert2550 = true := by
  decide +kernel

def lpqOrder10Cert2551 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6735,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2551_valid : lpqSparseCertificateCheck lpqOrder10Cert2551 = true := by
  decide +kernel

def lpqOrder10Cert2552 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6740,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (5, 9)],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 5), (4, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(206, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2552_valid : lpqSparseCertificateCheck lpqOrder10Cert2552 = true := by
  decide +kernel

def lpqOrder10Cert2553 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6747,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2553_valid : lpqSparseCertificateCheck lpqOrder10Cert2553 = true := by
  decide +kernel

def lpqOrder10Cert2554 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6748,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2554_valid : lpqSparseCertificateCheck lpqOrder10Cert2554 = true := by
  decide +kernel

def lpqOrder10Cert2555 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6757,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  demands := [(0, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2555_valid : lpqSparseCertificateCheck lpqOrder10Cert2555 = true := by
  decide +kernel

def lpqOrder10Cert2556 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6758,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2556_valid : lpqSparseCertificateCheck lpqOrder10Cert2556 = true := by
  decide +kernel

def lpqOrder10Cert2557 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6759,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2557_valid : lpqSparseCertificateCheck lpqOrder10Cert2557 = true := by
  decide +kernel

def lpqOrder10Cert2558 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6766,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2558_valid : lpqSparseCertificateCheck lpqOrder10Cert2558 = true := by
  decide +kernel

def lpqOrder10Cert2559 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6818,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (5, 8)],
  demands := [(0, 4), (0, 5), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(4, ((24 : ℚ) / (1 : ℚ))), (152, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2559_valid : lpqSparseCertificateCheck lpqOrder10Cert2559 = true := by
  decide +kernel

def lpqOrder10Cert2560 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6828,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (7, 9)],
  demands := [(0, 3), (1, 3), (1, 9), (4, 6), (4, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2560_valid : lpqSparseCertificateCheck lpqOrder10Cert2560 = true := by
  decide +kernel

def lpqOrder10Cert2561 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6829,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (5, 7), (5, 8), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2561_valid : lpqSparseCertificateCheck lpqOrder10Cert2561 = true := by
  decide +kernel

def lpqOrder10Cert2562 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6833,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  demands := [(1, 5), (2, 3), (2, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2562_valid : lpqSparseCertificateCheck lpqOrder10Cert2562 = true := by
  decide +kernel

def lpqOrder10Cert2563 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6837,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(1, 3), (1, 4), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2563_valid : lpqSparseCertificateCheck lpqOrder10Cert2563 = true := by
  decide +kernel

def lpqOrder10Cert2564 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6838,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(0, 2), (2, 3), (2, 4), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2564_valid : lpqSparseCertificateCheck lpqOrder10Cert2564 = true := by
  decide +kernel

def lpqOrder10Cert2565 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6839,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  demands := [(1, 4), (2, 4), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2565_valid : lpqSparseCertificateCheck lpqOrder10Cert2565 = true := by
  decide +kernel

def lpqOrder10Cert2566 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6840,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 7), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2566_valid : lpqSparseCertificateCheck lpqOrder10Cert2566 = true := by
  decide +kernel

def lpqOrder10Cert2567 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6848,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2567_valid : lpqSparseCertificateCheck lpqOrder10Cert2567 = true := by
  decide +kernel

end Erdos23
