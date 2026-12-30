module main(input clk, input valid, input [3:0] addr);

  // 1800-2017 19.8.1: sample method with arguments
  covergroup cg with function sample(bit [3:0] a, bit write);
    cp_a: coverpoint a { bins low = {[0:7]}; bins high = {[8:15]}; }
    cp_w: coverpoint write { bins rd = {0}; bins wr = {1}; }
    a_x_w: cross cp_a, cp_w;
  endgroup

  cg c = new;

  // reads from low addresses, writes to high addresses
  always_ff @(posedge clk)
    if(valid) begin
      if(addr < 8)
        c.sample(addr, 0);
      else
        c.sample(addr, 1);
    end

endmodule
