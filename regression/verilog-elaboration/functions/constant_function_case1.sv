module main(output wire [7:0] y);

  function automatic integer choose(input integer x);
    case (x)
      0: choose = 10;
      1, 2: choose = 20;
      default: choose = 30;
    endcase
  endfunction

  localparam A = choose(0);
  localparam B = choose(2);
  localparam C = choose(7);

  assign y = A + B + C;

  p0: assert final (y == 60);

endmodule
