module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqOrder10Cert0792 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2406,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 2), (0, 3), (2, 5), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0792_valid : lpqSparseCertificateCheck lpqOrder10Cert0792 = true := by
  decide +kernel

def lpqOrder10Cert0793 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2407,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(2, 5), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0793_valid : lpqSparseCertificateCheck lpqOrder10Cert0793 = true := by
  decide +kernel

def lpqOrder10Cert0794 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2408,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0794_valid : lpqSparseCertificateCheck lpqOrder10Cert0794 = true := by
  decide +kernel

def lpqOrder10Cert0795 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2409,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0795_valid : lpqSparseCertificateCheck lpqOrder10Cert0795 = true := by
  decide +kernel

def lpqOrder10Cert0796 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2410,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0796_valid : lpqSparseCertificateCheck lpqOrder10Cert0796 = true := by
  decide +kernel

def lpqOrder10Cert0797 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2411,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0797_valid : lpqSparseCertificateCheck lpqOrder10Cert0797 = true := by
  decide +kernel

def lpqOrder10Cert0798 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2412,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0798_valid : lpqSparseCertificateCheck lpqOrder10Cert0798 = true := by
  decide +kernel

def lpqOrder10Cert0799 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2413,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0799_valid : lpqSparseCertificateCheck lpqOrder10Cert0799 = true := by
  decide +kernel

def lpqOrder10Cert0800 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2425,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(56, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0800_valid : lpqSparseCertificateCheck lpqOrder10Cert0800 = true := by
  decide +kernel

def lpqOrder10Cert0801 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2426,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (475, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0801_valid : lpqSparseCertificateCheck lpqOrder10Cert0801 = true := by
  decide +kernel

def lpqOrder10Cert0802 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2427,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 3), (0, 5), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0802_valid : lpqSparseCertificateCheck lpqOrder10Cert0802 = true := by
  decide +kernel

def lpqOrder10Cert0803 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2429,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0803_valid : lpqSparseCertificateCheck lpqOrder10Cert0803 = true := by
  decide +kernel

def lpqOrder10Cert0804 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2430,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (475, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0804_valid : lpqSparseCertificateCheck lpqOrder10Cert0804 = true := by
  decide +kernel

def lpqOrder10Cert0805 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2432,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0805_valid : lpqSparseCertificateCheck lpqOrder10Cert0805 = true := by
  decide +kernel

def lpqOrder10Cert0806 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2433,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (0, 3), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0806_valid : lpqSparseCertificateCheck lpqOrder10Cert0806 = true := by
  decide +kernel

def lpqOrder10Cert0807 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2435,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 2), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0807_valid : lpqSparseCertificateCheck lpqOrder10Cert0807 = true := by
  decide +kernel

def lpqOrder10Cert0808 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2437,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0808_valid : lpqSparseCertificateCheck lpqOrder10Cert0808 = true := by
  decide +kernel

def lpqOrder10Cert0809 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2439,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  demands := [(3, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0809_valid : lpqSparseCertificateCheck lpqOrder10Cert0809 = true := by
  decide +kernel

def lpqOrder10Cert0810 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2440,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0810_valid : lpqSparseCertificateCheck lpqOrder10Cert0810 = true := by
  decide +kernel

def lpqOrder10Cert0811 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2441,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0811_valid : lpqSparseCertificateCheck lpqOrder10Cert0811 = true := by
  decide +kernel

def lpqOrder10Cert0812 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2442,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0812_valid : lpqSparseCertificateCheck lpqOrder10Cert0812 = true := by
  decide +kernel

def lpqOrder10Cert0813 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2447,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  demands := [(0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0813_valid : lpqSparseCertificateCheck lpqOrder10Cert0813 = true := by
  decide +kernel

def lpqOrder10Cert0814 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2448,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(0, 3), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0814_valid : lpqSparseCertificateCheck lpqOrder10Cert0814 = true := by
  decide +kernel

def lpqOrder10Cert0815 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2450,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0815_valid : lpqSparseCertificateCheck lpqOrder10Cert0815 = true := by
  decide +kernel

end Erdos23
