module main(input clk, input push, input pop);

  // a queue with four entries
  reg [2:0] count = 0;

  wire full = count == 4;
  wire empty = count == 0;
  wire do_push = push && !full;
  wire do_pop = pop && !empty;

  always_ff @(posedge clk)
    count <= count + do_push - do_pop;

  // 1800-2017 19.5: the coverpoint is an expression
  covergroup cg @(posedge clk);
    cp_flags: coverpoint {full, empty} {
      bins neither = {2'b00};
      bins empty = {2'b01};
      bins full = {2'b10};
      bins both = {2'b11};                // cannot be covered
    }
    cp_push_full: coverpoint push && full {
      bins hit = {1};                     // the attempt to overflow
    }
  endgroup

  cg c = new;

endmodule
