// continue cannot be used in a fork to control a loop outside of it (12.8)
module m;
  task t;
    repeat (3)
      fork
        begin
          continue;
        end
      join_none
  endtask
endmodule
