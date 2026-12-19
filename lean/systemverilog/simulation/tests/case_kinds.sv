// case, casez, casex and case inside (12.5): for all 4-bit values and with
// x and z bits in the case expression: z bits (casez) and x and z bits
// (casex) of either side are don't-care, case compares x and z exactly,
// case inside uses ranges and ==? (x and z of the case expression are not
// wildcards, 12.5.4); case of strings and reals, case (1'b1), unique and
// priority case.
module tb;
  logic [3:0] v;
  int n;
  string s;
  real r;
  logic [3:0] xz [6] = '{4'b1zz1, 4'b10z1, 4'b0xx0, 4'b0x1x, 4'b10x1, 4'b11xz};
  function automatic string kz(logic [3:0] x);
    casez (x)
      4'b1??1: return "1??1";
      4'b01zz: return "01zz";
      4'b0000: return "0000";
      default: return "def";
    endcase
  endfunction
  function automatic string kx(logic [3:0] x);
    casex (x)
      4'b1x0x: return "1x0x";
      4'b0011: return "0011";
      default: return "def";
    endcase
  endfunction
  function automatic string kc(logic [3:0] x);
    case (x)
      4'b10x1: return "10x1";
      4'b10z1: return "10z1";
      4'b1001, 4'b1011: return "10?1";
      default: return "def";
    endcase
  endfunction
  function automatic string ki(logic [3:0] x);
    case (x) inside
      [4'd1:4'd3], 4'd9: return "1-3,9";
      4'b11??: return "11??";
      [4'd5:4'd6]: return "5-6";
      default: return "def";
    endcase
  endfunction
  initial begin
    for (int i = 0; i < 16; i++) begin
      v = i;
      $display("%b: %s %s %s %s", v, kz(v), kx(v), kc(v), ki(v));
    end
    // x and z bits in the case expression (12.5.1, 12.5.4)
    foreach (xz[j]) begin
      v = xz[j];
      $display("%b: %s %s %s %s", v, kz(v), kx(v), kc(v), ki(v));
    end
    s = "two";
    case (s)
      "one": n = 1;
      "two": n = 2;
      default: n = 0;
    endcase
    $display("%0d", n);
    r = 2.5;
    case (r)
      1.0: n = 1;
      2.5: n = 25;
      default: n = 0;
    endcase
    $display("%0d", n);
    n = 7;
    case (1'b1)
      n < 5: s = "small";
      n < 10: s = "medium";
      default: s = "large";
    endcase
    $display("%s", s);
    unique case (n)
      6, 7: s = "six or seven";
      8: s = "eight";
    endcase
    $display("%s", s);
    priority casez (n[3:0])
      4'b1???: s = "8+";
      4'b01??: s = "4-7";
      default: s = "low";
    endcase
    $display("%s", s);
  end
endmodule
