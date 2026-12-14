module main(input clk, input start);

  parameter TEST = 1;

  reg [3:0] counter = 0;

  always @(posedge clk)
    if(start && counter == 0)
      counter <= 9;
    else if(counter != 0)
      counter <= counter - 1;

  generate
    if(TEST == 1)
    begin : test1
      p1: assert property (@(posedge clk) counter <= 9);
    end
    else if(TEST == 2)
    begin : test2
      p2: assert property (@(posedge clk) start && counter == 0 |=> counter == 9);
    end
  endgenerate

endmodule
