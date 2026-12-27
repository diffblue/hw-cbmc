package p;
  function automatic logic [3:0] flip4(input logic [3:0] x);
    return {x[0], x[1], x[2], x[3]};
  endfunction
endpackage

// wildcard import in the module header
module main
  import p::*;
  ();
  wire [3:0] o = flip4(4'b0011);
  assert final (o == 4'b1100);
endmodule
