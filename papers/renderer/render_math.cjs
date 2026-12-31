const fs = require('fs');
const path = require('path');
const location = path.join(__dirname, 'node_modules', 'katex');
if (!fs.existsSync(path.join(location, 'package.json'))) {
  throw new Error('Install KaTeX with npm ci in the folder Current Papers/renderer.');
}
const katex = require(location);
const expressions = JSON.parse(fs.readFileSync(0, 'utf8'));
const mathml = expressions.map(({tex, display}) => katex.renderToString(tex, {
  output: 'mathml', displayMode: display, throwOnError: true, strict: 'error',
}));
process.stdout.write(JSON.stringify({version: katex.version, mathml}));
