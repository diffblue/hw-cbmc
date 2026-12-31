#include <assert.h>

/* Unwinding Bound */

extern const unsigned int bound;

/* Next Timeframe  */

void next_timeframe(void);
void set_inputs(void);

// type declarations
typedef unsigned char _u8;

// Block Verilog::$root.top.named.sub

struct block_top_named_sub
{
  _u8 twice;
};

// Block Verilog::$root.top.named

struct block_top_named
{
  _u8 last;
  struct block_top_named_sub sub;
};

// Block Verilog::$root.top.genblk1

struct block_top_genblk1
{
  _u8 counter;
};

// Module Verilog::top

struct module_top
{
  _Bool clk;
  _u8 in;
  struct block_top_named named;
  struct block_top_genblk1 genblk1;
};

// top module
extern struct module_top top;

int main()
{
  // tf 0
  assert(top.genblk1.counter == 0);
  assert(top.named.last == 0);
  top.in = 10;
  set_inputs();
  next_timeframe();

  // tf 1
  assert(top.genblk1.counter == 1);
  assert(top.named.last == 10);
  assert(top.named.sub.twice == 20);
  top.in = 21;
  set_inputs();
  next_timeframe();

  // tf 2
  assert(top.genblk1.counter == 2);
  assert(top.named.sub.twice == 42);

#ifdef WRONG
  assert(top.genblk1.counter == 3); // fails, it's 2
#endif
}
