// Translation validation of annotations built outside `propagate`: the
// expression and the labels of a case statement, of a generate `case`, of
// a `case` production of a randsequence (18.17.3) and of a case statement
// of a constant function are evaluated at their common type (12.5); an
// enum name in the value of a later name of the same enum (6.19).
module validate_case;
  function automatic int f(input logic [1:0] x);
    case (x)
      3'b101: return 1;
      2'b01: return 2;
      default: return 0;
    endcase
  endfunction
  localparam int P = f(2'b01);
  localparam logic [1:0] Q = 2'b01;
  logic [3:0] a;
  logic [7:0] b;
  always_comb
    case (a)
      8'hf3: b = 1;
      4'h3, 2'b11: b = 2;
      default: b = 0;
    endcase
  always_comb
    case (a) inside
      [8'd1 : 8'd3]: b = 3;
      default: b = 0;
    endcase
  typedef enum { A = 1, B = A + 10 } e_t;
  e_t e = B;
  generate
    case (Q)
      3'b101: begin : g1 wire w; end
      default: begin : g2 wire w; end
    endcase
  endgenerate
  initial
    randsequence (main)
      main : case (a) 8'h13 : x; 2'b11 : y; default : y; endcase;
      x : { b = 1; };
      y : { b = 2; };
    endsequence
endmodule
