// randcase (18.16) and randsequence (18.17): weights, code blocks,
// if/case/repeat productions, rand join, production arguments and values,
// break and return.
function int F();
  int x;
  static int return_on = 1;
  randsequence( main )
    main : first second third | first := 2 { x = 1; } | rand join (0.5) first second;
    first : add(10) | { x = x + 20; } := (x + 1);
    second : { if (return_on == 1) return; x = x + 10; };
    third : if (x > 3) first else second | repeat (2) first | case (x) 1, 2: first; default second; endcase;
    void add(int y) : { x = x + y; };
  endsequence
  return x;
endfunction

function int G();
  randsequence()
    int top : val { return val + 1; };
    int val : { return 41; };
  endsequence
  return 0;
endfunction

module top;
  int x, a;
  initial begin
    x = F();
    randcase
      3 : a = 1;
      1 : a = 2;
      x + 1 : a = 3;
      0 : a = 4;
    endcase
  end
endmodule
