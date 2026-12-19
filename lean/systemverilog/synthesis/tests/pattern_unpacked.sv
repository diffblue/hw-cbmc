// Assignment patterns of unpacked types (10.9): unpacked arrays (10.9.1)
// with positional items, index keys, default:, replication and nested
// patterns, and unpacked structures (10.9.2) with positional items, member
// keys and default:.  Each element and member is a signal.
typedef struct { logic [3:0] a; logic [7:0] b; logic c; } s_t;
module pattern_unpacked(input logic [3:0] x, input logic [7:0] y,
    output logic [3:0] o0, o1, o2, o3, p0, p1, p2, q0, q1, q2, q3,
    output logic [3:0] sa, output logic [7:0] sb, output logic sc,
    output logic [3:0] ta, output logic [7:0] tb, output logic tc,
    output logic [3:0] m00, m12, output logic [7:0] e1b);
  logic [3:0] arr [0:3];
  logic [3:0] dn [2:0];
  logic [3:0] r [0:3];
  logic [3:0] m [0:1][0:2];
  s_t s, t;
  s_t e [0:1];
  assign arr = '{x, 4'd1, 4'd2, ~x};          // positional
  assign dn = '{0: x, default: 4'hf};          // index key and default
  assign r = '{2{x, 4'd5}};                    // replication
  assign m = '{'{x, 1, 2}, '{3, 4, ~x}};       // nested
  assign s = '{b: y, a: x, c: 1'b1};           // member keys
  assign t = '{default: x};                    // each member: x at its type
  assign e = '{'{x, y, 0}, '{a: ~x, b: y + 1, c: 1}};
  assign o0 = arr[0]; assign o1 = arr[1];
  assign o2 = arr[2]; assign o3 = arr[3];
  assign p0 = dn[0]; assign p1 = dn[1]; assign p2 = dn[2];
  assign q0 = r[0]; assign q1 = r[1]; assign q2 = r[2]; assign q3 = r[3];
  assign m00 = m[0][0]; assign m12 = m[1][2];
  assign sa = s.a; assign sb = s.b; assign sc = s.c;
  assign ta = t.a; assign tb = t.b; assign tc = t.c;
  assign e1b = e[1].b;
endmodule
