// Constants that are not integral, $countbits, plusargs, and type keys and
// nested defaults of assignment patterns (10.9.2).
module const_eval(input logic [7:0] a, output int i, output logic [7:0] n1, n0, n2,
                  output logic t, output int x, y, z);
  typedef struct { int u; int v; } st;
  typedef struct { bit [7:0] k; st s; int arr[2]; } nested;
  st s = '{v: 2, int: 4, default: 5};
  nested n = '{k: 1, default: 9};
  assign i = integer'(-1.5) + (2.5 > 1.0);
  assign n1 = $countbits(a, '1);
  assign n0 = $countbits(a, '0, 'x);
  assign n2 = $countbits(a, '0, '1);
  assign t = $test$plusargs("T");
  assign x = s.u;
  assign y = s.v;
  assign z = n.k + n.s.v + n.arr[1];
endmodule
