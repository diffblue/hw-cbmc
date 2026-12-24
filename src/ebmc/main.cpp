/*******************************************************************\

Module: Main Module 

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/*

  EBMC
  Enhanced Bounded Model Checking
  Copyright (C) 2002 Daniel Kroening <kroening@handshake.de>

  Purpose: Main Module

*/

#include "ebmc_parse_options.h"

#if defined(__unix__) || defined(__APPLE__)
#  include <cstddef>
#  include <iostream>
#  include <pthread.h>
#  define EBMC_LARGE_STACK_THREAD
#endif

#ifdef EBMC_LARGE_STACK_THREAD
namespace
{
struct main_argst
{
  int argc;
  const char **argv;
  int result;
};

void *main_on_thread(void *p)
{
  auto &args = *static_cast<main_argst *>(p);
  ebmc_parse_optionst ebmc_parse_options(args.argc, args.argv);
  args.result = ebmc_parse_options.main();
  return nullptr;
}
} // namespace
#endif

/*******************************************************************\

Function: main

  Inputs:

 Outputs:

 Purpose:

\*******************************************************************/

int main(int argc, const char **argv)
{
#ifdef EBMC_LARGE_STACK_THREAD
  // Several passes walk expressions recursively, and the values of a loop
  // over N entries are N deep. The main thread's stack (8 MB on macOS and
  // on most Linux systems) is not enough beyond a few thousand entries.
  // Run on a thread with 1 GB of stack, which is reserved, not used.
  main_argst args{argc, argv, 0};
  pthread_attr_t attr;
  pthread_t thread;
  if(pthread_attr_init(&attr) == 0)
  {
    const bool created =
      pthread_attr_setstacksize(&attr, std::size_t(1) << 30) == 0 &&
      pthread_create(&thread, &attr, main_on_thread, &args) == 0;
    pthread_attr_destroy(&attr);
    if(created)
    {
      pthread_join(thread, nullptr);
      return args.result;
    }
  }
  std::cerr << "warning: no thread with a large stack, "
               "running on the main thread\n";
  main_on_thread(&args);
  return args.result;
#else
  ebmc_parse_optionst ebmc_parse_options(argc, argv);
  return ebmc_parse_options.main();
#endif
}
