// Parse trees checked by tests/run.sh (--show-parse)
module show;
  // a data type as the argument of $bits and the array query functions
  // (A.8.2, 20.6.2, 20.7)
  localparam int B = $bits(logic [11:3]);
  localparam int H = $high(bit [7:2]);
  // const ref (13.5.2)
  function automatic int f(const ref int x, ref int y);
    return x + y;
  endfunction
  // the ports of a production (A.6.12, 18.17.7)
  initial
    randsequence (main)
      main : add(1);
      void add(int y) : { $display("%0d", y); };
    endsequence
  // drive and charge strengths (A.2.2.2)
  wire (pull1, weak0) w = 1'b1;
  trireg (small) t;
  assign (strong0, pull1) w = 1'b0;
  wire v;
  assign v = 1'b0;
  and (weak0, highz1) g (w, v, v);
  // the unpacked dimensions of DPI arguments (35.5.6)
  import "DPI-C" function void dpi_f(input int a [3:0], output bit [7:0] b [2]);
endmodule
