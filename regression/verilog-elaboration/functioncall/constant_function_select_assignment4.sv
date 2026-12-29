// Constant functions with assignments to selects in port widths, generate
// conditions and parameter values (1800-2017 11.2.1, 13.4.3).
function automatic int one_hot(input int n);
  one_hot = 0;
  one_hot[n] = 1;
endfunction

module main;

  // the initial value of the variable is given
  function automatic logic [7:0] initialized();
    logic [7:0] v = 8'hff;
    v[0] = 0;
    initialized = v;
  endfunction

  // a call in an argument does not change the arguments of the outer call
  function automatic logic [7:0] set(input logic [7:0] v, input int n);
    set = v;
    set[n] = 1;
  endfunction

  localparam P0 = initialized();
  localparam P1 = set(8'h80, set(0, 0));

  p0: assert final (P0 == 8'hfe);
  p1: assert final (P1 == 8'h82);

  wire [one_hot(3)-1:0] data;
  sub #(one_hot(2)) sub(data);

  generate
    if(one_hot(1) == 2)
      p2: assert final ($bits(data) == 8);
    else
      p3: assert final (0);
  endgenerate

endmodule

module sub #(parameter N = 1)(input [one_hot(N - 1)-1:0] data);

  p4: assert final (N == 4 && $bits(data) == 8);

endmodule
