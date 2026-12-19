// Unpacked arrays in the set of an inside expression (11.4.13) and of a
// case inside item (12.5.4): their elements are compared, also of nested
// arrays, dynamic arrays, queues and associative arrays; in simulation
// and in constant expressions.
module inside_arrays;
  int q [$] = '{1, 3, 5};
  int fa [2][2] = '{'{10, 20}, '{30, 40}};
  byte d [];
  int aa [string];
  logic [3:0] w [2] = '{4'b1x00, 4'b0011};
  typedef int ia_t [3];
  localparam ia_t PA = '{1, 3, 5};
  localparam bit P3 = 3 inside {PA}, P4 = 4 inside {PA, 7}, P7 = 7 inside {PA, 7};
  localparam bit PN = -1 inside {PA, 255};
  int v;

  initial begin
    $display("q: %0d %0d %0d", 3 inside {q}, 4 inside {q}, 4 inside {q, [4:6]});
    $display("fa: %0d %0d", 30 inside {fa}, 25 inside {fa});
    d = new[2]; d[0] = -2; d[1] = 7;
    // the elements are converted to the common type (int, signed): -2
    $display("d: %0d %0d %0d", -2 inside {d}, 254 inside {d}, 7 inside {0, d});
    aa["a"] = 8; aa["b"] = 9;
    $display("aa: %0d %0d", 9 inside {aa}, 10 inside {aa});
    // x bits of a set element do not count (==?, 11.4.13)
    $display("w: %0d %0d %0d", 4'b1100 inside {w}, 4'b1000 inside {w}, 4'b0010 inside {w});
    q.delete();
    $display("empty: %0d", 1 inside {q});
    $display("const: %0d %0d %0d %0d", P3, P4, P7, PN);
    for (v = 0; v < 7; v += 3)
      case (v) inside
        PA, 2: $display("case %0d: in PA", v);
        default: $display("case %0d: not in PA", v);
      endcase
  end
endmodule
