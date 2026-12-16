module
public import Erdos23.LPQSparseCertificateCommon
public section
namespace Erdos23

def lpqK8Cert0144 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 341,
  edges := [(0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0144_valid : lpqSparseCertificateCheck lpqK8Cert0144 = true := by
  decide +kernel

def lpqK8Cert0145 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 345,
  edges := [(0, 2), (1, 3), (1, 7), (2, 4), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0145_valid : lpqSparseCertificateCheck lpqK8Cert0145 = true := by
  decide +kernel

def lpqK8Cert0146 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 346,
  edges := [(0, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0146_valid : lpqSparseCertificateCheck lpqK8Cert0146 = true := by
  decide +kernel

def lpqK8Cert0147 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 350,
  edges := [(0, 1), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 4), (0, 5), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(126, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0147_valid : lpqSparseCertificateCheck lpqK8Cert0147 = true := by
  decide +kernel

def lpqK8Cert0148 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 356,
  edges := [(0, 1), (1, 7), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0148_valid : lpqSparseCertificateCheck lpqK8Cert0148 = true := by
  decide +kernel

def lpqK8Cert0149 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 357,
  edges := [(0, 1), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0149_valid : lpqSparseCertificateCheck lpqK8Cert0149 = true := by
  decide +kernel

def lpqK8Cert0150 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 359,
  edges := [(0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0150_valid : lpqSparseCertificateCheck lpqK8Cert0150 = true := by
  decide +kernel

def lpqK8Cert0151 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 362,
  edges := [(0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(89, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0151_valid : lpqSparseCertificateCheck lpqK8Cert0151 = true := by
  decide +kernel

def lpqK8Cert0152 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 363,
  edges := [(0, 1), (0, 2), (1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0152_valid : lpqSparseCertificateCheck lpqK8Cert0152 = true := by
  decide +kernel

def lpqK8Cert0153 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 364,
  edges := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0153_valid : lpqSparseCertificateCheck lpqK8Cert0153 = true := by
  decide +kernel

def lpqK8Cert0154 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 365,
  edges := [(0, 4), (0, 6), (1, 4), (1, 6), (2, 5), (2, 7), (3, 5), (3, 7), (4, 7), (5, 6), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0154_valid : lpqSparseCertificateCheck lpqK8Cert0154 = true := by
  decide +kernel

def lpqK8Cert0155 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 368,
  edges := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0155_valid : lpqSparseCertificateCheck lpqK8Cert0155 = true := by
  decide +kernel

def lpqK8Cert0156 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 372,
  edges := [(0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 7), (1, 6), (2, 5), (3, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0156_valid : lpqSparseCertificateCheck lpqK8Cert0156 = true := by
  decide +kernel

def lpqK8Cert0157 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 373,
  edges := [(0, 1), (0, 2), (1, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 5), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0157_valid : lpqSparseCertificateCheck lpqK8Cert0157 = true := by
  decide +kernel

def lpqK8Cert0158 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 374,
  edges := [(0, 2), (0, 5), (1, 3), (1, 6), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0158_valid : lpqSparseCertificateCheck lpqK8Cert0158 = true := by
  decide +kernel

def lpqK8Cert0159 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 376,
  edges := [(0, 1), (0, 4), (1, 5), (2, 4), (2, 7), (3, 5), (3, 6), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0159_valid : lpqSparseCertificateCheck lpqK8Cert0159 = true := by
  decide +kernel

def lpqK8Cert0160 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 377,
  edges := [(0, 3), (0, 5), (1, 3), (1, 6), (2, 4), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0160_valid : lpqSparseCertificateCheck lpqK8Cert0160 = true := by
  decide +kernel

def lpqK8Cert0161 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 378,
  edges := [(0, 1), (0, 2), (1, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0161_valid : lpqSparseCertificateCheck lpqK8Cert0161 = true := by
  decide +kernel

def lpqK8Cert0162 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 379,
  edges := [(0, 1), (0, 6), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0162_valid : lpqSparseCertificateCheck lpqK8Cert0162 = true := by
  decide +kernel

def lpqK8Cert0163 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 381,
  edges := [(0, 3), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0163_valid : lpqSparseCertificateCheck lpqK8Cert0163 = true := by
  decide +kernel

def lpqK8Cert0164 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 382,
  edges := [(0, 1), (0, 6), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0164_valid : lpqSparseCertificateCheck lpqK8Cert0164 = true := by
  decide +kernel

def lpqK8Cert0165 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 384,
  edges := [(0, 1), (0, 6), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0165_valid : lpqSparseCertificateCheck lpqK8Cert0165 = true := by
  decide +kernel

def lpqK8Cert0166 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 388,
  edges := [(0, 4), (0, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0166_valid : lpqSparseCertificateCheck lpqK8Cert0166 = true := by
  decide +kernel

def lpqK8Cert0167 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 389,
  edges := [(0, 2), (0, 6), (1, 3), (1, 7), (2, 4), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0167_valid : lpqSparseCertificateCheck lpqK8Cert0167 = true := by
  decide +kernel

end Erdos23
