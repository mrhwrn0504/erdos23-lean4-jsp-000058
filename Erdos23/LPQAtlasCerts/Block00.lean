module
public import Erdos23.LPQAtlasCertificateCommon
public section
namespace Erdos23

def lpqAtlasCertificate00 : LPQAtlasCertificate := {
  vertexCount := 1,
  edges := [],
  demands := [],
  weights := [],
  dualCuts := [((0 : ℚ) / (1 : ℚ))],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqAtlasCertificate00_valid : lpqAtlasCertificateCheck lpqAtlasCertificate00 = true := by
  decide +kernel

def lpqAtlasCertificate01 : LPQAtlasCertificate := {
  vertexCount := 2,
  edges := [(0, 1)],
  demands := [],
  weights := [],
  dualCuts := [((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ))],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqAtlasCertificate01_valid : lpqAtlasCertificateCheck lpqAtlasCertificate01 = true := by
  decide +kernel

def lpqAtlasCertificate02 : LPQAtlasCertificate := {
  vertexCount := 3,
  edges := [(0, 1), (0, 2)],
  demands := [],
  weights := [],
  dualCuts := [((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ))],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqAtlasCertificate02_valid : lpqAtlasCertificateCheck lpqAtlasCertificate02 = true := by
  decide +kernel

def lpqAtlasCertificate03 : LPQAtlasCertificate := {
  vertexCount := 4,
  edges := [(0, 3), (1, 3), (2, 3)],
  demands := [],
  weights := [],
  dualCuts := [((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ))],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqAtlasCertificate03_valid : lpqAtlasCertificateCheck lpqAtlasCertificate03 = true := by
  decide +kernel

def lpqAtlasCertificate04 : LPQAtlasCertificate := {
  vertexCount := 4,
  edges := [(0, 1), (0, 3), (1, 2)],
  demands := [],
  weights := [],
  dualCuts := [((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ))],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqAtlasCertificate04_valid : lpqAtlasCertificateCheck lpqAtlasCertificate04 = true := by
  decide +kernel

def lpqAtlasCertificate05 : LPQAtlasCertificate := {
  vertexCount := 4,
  edges := [(0, 1), (0, 3), (1, 2), (2, 3)],
  demands := [],
  weights := [],
  dualCuts := [((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ))],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqAtlasCertificate05_valid : lpqAtlasCertificateCheck lpqAtlasCertificate05 = true := by
  decide +kernel

def lpqAtlasCertificate06 : LPQAtlasCertificate := {
  vertexCount := 5,
  edges := [(0, 4), (1, 4), (2, 4), (3, 4)],
  demands := [],
  weights := [],
  dualCuts := [((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ))],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqAtlasCertificate06_valid : lpqAtlasCertificateCheck lpqAtlasCertificate06 = true := by
  decide +kernel

def lpqAtlasCertificate07 : LPQAtlasCertificate := {
  vertexCount := 5,
  edges := [(0, 4), (1, 3), (2, 3), (3, 4)],
  demands := [],
  weights := [],
  dualCuts := [((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ)), ((0 : ℚ) / (1 : ℚ))],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqAtlasCertificate07_valid : lpqAtlasCertificateCheck lpqAtlasCertificate07 = true := by
  decide +kernel

end Erdos23
