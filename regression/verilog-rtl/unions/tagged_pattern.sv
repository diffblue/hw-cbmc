// Tagged patterns (12.6) are not synthesized
module main(input bit [4:0] a, output bit [3:0] b);
  typedef union tagged packed { bit [3:0] A; bit [3:0] B; } u_t;
  u_t u;
  assign u = a;
  always_comb
    case (u) matches
      tagged B .*: b = 1;
      default: b = 0;
    endcase
endmodule
